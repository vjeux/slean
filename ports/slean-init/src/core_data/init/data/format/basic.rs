//! Init/Data/Format/Basic.lean (Lean 4, Apache 2.0): `Std.Format`'s combinators and its
//! Wadler-style renderer `Format.pretty` (spec 002 FR29). The renderer keeps Lean's algorithm
//! step for step (`spaceUptoLine`, `spaceUptoLine'`, `pushGroup`, `be`), with explicit stacks in
//! place of its recursion: the head of each Lean list is the top (last element) of a stack.

use lean_obj::closure::Closure;
use lean_obj::{Int, LString, LeanLazy, Nat, Value};
use lean_types::init::data::format::basic::{
    FlattenBehavior, Format, FormatApi, FormatView, ToFormat, ToFormatApi,
};
use lean_types::{List, ListApi};

static EMPTY: LeanLazy<LString> = LeanLazy::new(|| LString::new(""));

fn text(s: &str) -> Format {
    Format::text(LString::new(s))
}

/// `Std.Format.defWidth`.
#[lean_obj::lean_export("Std.Format.defWidth", module = "Init.Data.Format.Basic")]
pub fn def_width() -> Nat {
    Nat::small(120)
}

/// `Std.Format.fill f`: a group that breaks only the lines that do not fit.
#[lean_obj::lean_export("Std.Format.fill")]
pub fn fill(f: Format) -> Format {
    Format::group(f, FlattenBehavior::Fill)
}

/// `Std.Format.bracket l f r`: `l ++ f ++ r` nested by `l`'s length, in a group.
#[lean_obj::lean_export("Std.Format.bracket")]
pub fn bracket(l: LString, f: Format, r: LString) -> Format {
    let n = l.utf8_len();
    let body = Format::append(Format::append(Format::text(l), f), Format::text(r));
    Format::group(
        Format::nest(Int::from_i64(n as i64), body),
        FlattenBehavior::AllOrNone,
    )
}

/// `Std.Format.paren f`.
#[lean_obj::lean_export("Std.Format.paren")]
pub fn paren(f: Format) -> Format {
    bracket(LString::new("("), f, LString::new(")"))
}

/// `Std.Format.sbracket f`.
#[lean_obj::lean_export("Std.Format.sbracket")]
pub fn sbracket(f: Format) -> Format {
    bracket(LString::new("["), f, LString::new("]"))
}

/// `Std.Format.bracketFill l f r`: `bracket` as a fill group.
#[lean_obj::lean_export("Std.Format.bracketFill")]
pub fn bracket_fill(l: LString, f: Format, r: LString) -> Format {
    let n = l.utf8_len();
    let body = Format::append(Format::append(Format::text(l), f), Format::text(r));
    fill(Format::nest(Int::from_i64(n as i64), body))
}

/// `Std.Format.nestD f`: nested by the default indentation, 2.
#[lean_obj::lean_export("Std.Format.nestD")]
pub fn nest_d(f: Format) -> Format {
    Format::nest(Int::from_i64(2), f)
}

/// `Std.Format.indentD f`: `nestD (line ++ f)`.
#[lean_obj::lean_export("Std.Format.indentD")]
pub fn indent_d(f: Format) -> Format {
    nest_d(Format::append(Format::line(), f))
}

/// `Std.Format.join xs`: `xs.foldl (· ++ ·) ""`.
#[lean_obj::lean_export("Std.Format.join")]
pub fn join(xs: List<Format>) -> Format {
    xs.iter().fold(Format::text(EMPTY.get().clone()), |acc, x| {
        Format::append(acc, x.clone())
    })
}

/// `format a` with a `ToFormat` instance.
fn format_with(inst: &ToFormat<lean_obj::Obj>, a: &lean_obj::Obj) -> Format {
    Format::from_obj(Closure::cast_ref(inst.format()).apply1(a.clone()))
}

/// `Std.Format.prefixJoin pre xs`: `pre` before each element.
#[lean_obj::lean_export("Std.Format.prefixJoin", erased = [0], red_arg(x1, x2, x3))]
pub fn prefix_join(inst: ToFormat<lean_obj::Obj>, pre: Format, xs: List<lean_obj::Obj>) -> Format {
    let mut it = xs.iter();
    let Some(a) = it.next() else {
        return Format::nil();
    };
    let first = Format::append(pre.clone(), format_with(&inst, a));
    it.fold(first, |acc, a| {
        Format::append(Format::append(acc, pre.clone()), format_with(&inst, a))
    })
}

// ----- The renderer -----

/// Lean's `Int` as the renderer's indentation arithmetic sees it (indentations are small;
/// values beyond `i64` saturate).
fn int(i: &Int) -> i128 {
    match (i.to_i64(), i.parts()) {
        (Some(v), _) => i128::from(v),
        (None, Some((true, _))) => i128::from(i64::MIN),
        (None, _) => i128::from(i64::MAX),
    }
}

/// `Int.toNat`.
fn to_nat(i: i128) -> usize {
    usize::try_from(i.max(0)).unwrap_or(usize::MAX)
}

/// `SpaceResult`.
#[derive(Clone, Copy, Default)]
struct SpaceResult {
    found_line: bool,
    found_flattened_hard_line: bool,
    space: u64,
}

/// `spaceUptoLine f flatten m w`, iteratively: `merge` adds the spaces of `append`'s parts until
/// one exceeds the remaining width or finds a line.
fn space_upto_line(f: &Format, flatten: bool, m: i128, w: u64) -> SpaceResult {
    let mut stack: Vec<(&Format, bool, i128)> = vec![(f, flatten, m)];
    let (mut acc, mut w) = (0u64, w);
    while let Some((f, flatten, m)) = stack.pop() {
        let r = match f.view() {
            FormatView::Append { a0, a1 } => {
                stack.push((a1, flatten, m));
                stack.push((a0, flatten, m));
                continue;
            }
            FormatView::Nest { indent, f } => {
                stack.push((f, flatten, m - int(indent)));
                continue;
            }
            FormatView::Group { a0, .. } => {
                stack.push((a0, true, m));
                continue;
            }
            FormatView::Tag { a1, .. } => {
                stack.push((a1, flatten, m));
                continue;
            }
            FormatView::Line => {
                if flatten {
                    SpaceResult {
                        space: 1,
                        ..Default::default()
                    }
                } else {
                    SpaceResult {
                        found_line: true,
                        ..Default::default()
                    }
                }
            }
            FormatView::Align { force } => {
                if flatten && !force {
                    SpaceResult::default()
                } else if (w as i128) < m {
                    SpaceResult {
                        space: to_nat(m - w as i128) as u64,
                        ..Default::default()
                    }
                } else {
                    SpaceResult {
                        found_line: true,
                        ..Default::default()
                    }
                }
            }
            FormatView::Text { a0 } => {
                let s = a0.as_str();
                match s.find('\n') {
                    Some(p) => SpaceResult {
                        found_line: true,
                        found_flattened_hard_line: flatten,
                        space: s[..p].chars().count() as u64,
                    },
                    None => SpaceResult {
                        space: s.chars().count() as u64,
                        ..Default::default()
                    },
                }
            }
            _ => SpaceResult::default(),
        };
        if r.space > w || r.found_line {
            return SpaceResult {
                space: acc.saturating_add(r.space),
                ..r
            };
        }
        acc += r.space;
        w -= r.space;
    }
    SpaceResult {
        space: acc,
        ..Default::default()
    }
}

/// `merge w r₁ r₂`.
fn merge(w: u64, r1: SpaceResult, r2: impl FnOnce(u64) -> SpaceResult) -> SpaceResult {
    if r1.space > w || r1.found_line {
        r1
    } else {
        let r2 = r2(w - r1.space);
        SpaceResult {
            space: r1.space.saturating_add(r2.space),
            ..r2
        }
    }
}

/// `WorkItem`.
#[derive(Clone)]
struct Item {
    f: Format,
    indent: i128,
    /// `activeTags`: how many tags end after this item.
    tags: usize,
}

/// `FlattenAllowability`.
#[derive(Clone, Copy, PartialEq)]
enum Fla {
    Allow(bool),
    Disallow,
}

impl Fla {
    fn should_flatten(self) -> bool {
        self == Fla::Allow(true)
    }
}

/// `WorkGroup`: `items` is a stack, its head last.
struct Group {
    fla: Fla,
    flb: FlattenBehavior,
    items: Vec<Item>,
}

/// `spaceUptoLine' gs col w` over groups given head first, each as its flatten flag and items.
fn space_upto_line_groups<'a>(
    groups: impl Iterator<Item = (bool, &'a [Item])>,
    col: u64,
    w: u64,
) -> SpaceResult {
    let (mut acc, mut w) = (0u64, w);
    for (flatten, items) in groups {
        for i in items.iter().rev() {
            let m = (w as i128 + col as i128) - i.indent;
            let r = space_upto_line(&i.f, flatten, m, w);
            if r.space > w || r.found_line {
                return SpaceResult {
                    space: acc.saturating_add(r.space),
                    ..r
                };
            }
            acc += r.space;
            w -= r.space;
        }
    }
    SpaceResult {
        space: acc,
        ..Default::default()
    }
}

/// `pushGroup flb items gs w`: the group of `items` on top of `gs`, flattened when it fits on the
/// rest of the line `k` is at.
fn push_group(flb: FlattenBehavior, items: Vec<Item>, gs: &mut Vec<Group>, w: u64, k: u64) {
    let flatten = flb == FlattenBehavior::AllOrNone;
    let wk = w.saturating_sub(k);
    let r = space_upto_line_groups(std::iter::once((flatten, items.as_slice())), k, wk);
    let r2 = merge(wk, r, |w2| {
        space_upto_line_groups(
            gs.iter()
                .rev()
                .map(|g| (g.fla.should_flatten(), g.items.as_slice())),
            k,
            w2,
        )
    });
    gs.push(Group {
        fla: Fla::Allow(!r.found_flattened_hard_line && r2.space <= wk),
        flb,
        items,
    });
}

/// What a rendering emits, a `MonadPrettyFormat` instance over a state of Rust's own: `pretty` keeps
/// the text, `Lean.Widget.TaggedText.prettyTagged` the tagged regions too.
pub trait Output {
    /// `pushOutput s`.
    fn push_output(&mut self, s: &str);
    /// `pushNewline indent`.
    fn push_newline(&mut self, indent: usize);
    /// `currColumn`.
    fn column(&self) -> u64;
    /// `startTag tag`.
    fn start_tag(&mut self, tag: &Nat);
    /// `endTags count`.
    fn end_tags(&mut self, count: usize);
}

/// `pretty`'s `State` and its `MonadPrettyFormat` instance.
struct State {
    out: String,
    column: u64,
}

impl Output for State {
    fn push_output(&mut self, s: &str) {
        self.out.push_str(s);
        self.column += s.chars().count() as u64;
    }

    fn push_newline(&mut self, indent: usize) {
        self.out.push('\n');
        self.out.extend(std::iter::repeat_n(' ', indent));
        self.column = indent as u64;
    }

    fn column(&self) -> u64 {
        self.column
    }

    fn start_tag(&mut self, _tag: &Nat) {}

    fn end_tags(&mut self, _count: usize) {}
}

/// `prettyM f w indent` in the monad of `st`.
pub fn render(f: Format, w: &Nat, indent: &Nat, st: &mut impl Output) {
    let w = w.to_u64().unwrap_or(u64::MAX);
    let indent = indent.to_u64().map_or(i128::from(i64::MAX), i128::from);
    let item = Item { f, indent, tags: 0 };
    let group = Group {
        fla: Fla::Disallow,
        flb: FlattenBehavior::AllOrNone,
        items: vec![item],
    };
    be(w, vec![group], st);
}

/// `be w gs`.
fn be(w: u64, mut gs: Vec<Group>, st: &mut impl Output) {
    loop {
        let Some(top) = gs.last_mut() else {
            return;
        };
        let Some(i) = top.items.pop() else {
            gs.pop();
            continue;
        };
        let (fla, flb) = (top.fla, top.flb);
        // `{ i with f }`
        let with = |f: &Format| Item { f: f.clone(), ..i };
        match i.f.view() {
            FormatView::Nil => st.end_tags(i.tags),
            FormatView::Tag { a0, a1 } => {
                st.start_tag(a0);
                top.items.push(Item {
                    tags: i.tags + 1,
                    ..with(a1)
                });
            }
            FormatView::Append { a0, a1 } => {
                top.items.push(with(a1));
                top.items.push(Item {
                    tags: 0,
                    ..with(a0)
                });
            }
            FormatView::Nest { indent, f } => top.items.push(Item {
                indent: i.indent + int(indent),
                ..with(f)
            }),
            FormatView::Text { a0 } => {
                let s = a0.as_str();
                match s.find('\n') {
                    None => {
                        st.push_output(s);
                        st.end_tags(i.tags);
                    }
                    Some(p) => {
                        st.push_output(&s[..p]);
                        st.push_newline(to_nat(i.indent));
                        top.items.push(with(&text(&s[p + 1..])));
                        if fla != Fla::Disallow {
                            let g = gs.pop().expect("the current group");
                            push_group(flb, g.items, &mut gs, w, st.column());
                        }
                    }
                }
            }
            FormatView::Line => match flb {
                FlattenBehavior::AllOrNone => {
                    if fla.should_flatten() {
                        st.push_output(" ");
                    } else {
                        st.push_newline(to_nat(i.indent));
                    }
                    st.end_tags(i.tags);
                }
                FlattenBehavior::Fill => {
                    let g = gs.pop().expect("the current group");
                    let items = g.items;
                    if fla.should_flatten() {
                        // `pushGroup .fill is gs (w - " ".length)`, kept when it still fits
                        let trial = push_group_fla(
                            FlattenBehavior::Fill,
                            &items,
                            &gs,
                            w.saturating_sub(1),
                            st.column(),
                        );
                        if trial.should_flatten() {
                            st.push_output(" ");
                            st.end_tags(i.tags);
                            gs.push(Group {
                                fla: trial,
                                flb: FlattenBehavior::Fill,
                                items,
                            });
                            continue;
                        }
                    }
                    // `breakHere`
                    st.push_newline(to_nat(i.indent));
                    st.end_tags(i.tags);
                    push_group(FlattenBehavior::Fill, items, &mut gs, w, st.column());
                }
            },
            FormatView::Align { force } => {
                if !(fla.should_flatten() && !force) {
                    let k = st.column();
                    if (k as i128) < i.indent {
                        st.push_output(&" ".repeat(to_nat(i.indent - k as i128)));
                    } else {
                        st.push_newline(to_nat(i.indent));
                    }
                }
                st.end_tags(i.tags);
            }
            FormatView::Group { a0, behavior } => {
                let item = with(a0);
                if fla.should_flatten() {
                    top.items.push(item);
                } else {
                    push_group(behavior, vec![item], &mut gs, w, st.column());
                }
            }
            _ => {}
        }
    }
}

/// The `fla` `pushGroup flb items gs w` gives its new group (at column `k`), without pushing it.
fn push_group_fla(flb: FlattenBehavior, items: &[Item], gs: &[Group], w: u64, k: u64) -> Fla {
    let flatten = flb == FlattenBehavior::AllOrNone;
    let wk = w.saturating_sub(k);
    let r = space_upto_line_groups(std::iter::once((flatten, items)), k, wk);
    let r2 = merge(wk, r, |w2| {
        space_upto_line_groups(
            gs.iter()
                .rev()
                .map(|g| (g.fla.should_flatten(), g.items.as_slice())),
            k,
            w2,
        )
    });
    Fla::Allow(!r.found_flattened_hard_line && r2.space <= wk)
}

/// `Std.Format.pretty f width indent column`: `f` rendered on lines of `width` columns,
/// starting at `column`, each new line indented by `indent`.
#[lean_obj::lean_export("Std.Format.pretty", boxed)]
pub fn pretty(f: Format, width: &Nat, indent: Nat, column: Nat) -> LString {
    let mut st = State {
        out: String::new(),
        column: column.to_u64().unwrap_or(u64::MAX),
    };
    render(f, width, &indent, &mut st);
    LString::new(&st.out)
}

// ----- Compiled lambdas of Init.Data.Format.Basic's instances (untyped) -----

/// `Format.instAppend`'s `append a b` (`_lam_0`).
#[lean_obj::lean_export("Std.Format.instAppend._lam_0")]
pub fn format_inst_append_lam(a: lean_obj::Obj, b: lean_obj::Obj) -> lean_obj::Obj {
    Format::append(Format::from_obj(a), Format::from_obj(b)).into_obj()
}

/// `Format.instCoeString`'s `coe s` (`_lam_0`): `Format.text s`.
#[lean_obj::lean_export("Std.Format.instCoeString._lam_0")]
pub fn format_inst_coe_string_lam(s: lean_obj::Obj) -> lean_obj::Obj {
    Format::text(LString::from_obj(s)).into_obj()
}

/// `instToFormatString`'s `format s` (`_lam_0`): `Format.text s`.
#[lean_obj::lean_export("Std.instToFormatString._lam_0")]
pub fn inst_to_format_string_lam(s: lean_obj::Obj) -> lean_obj::Obj {
    Format::text(LString::from_obj(s)).into_obj()
}

// ----- Std.Format.prettyM: the renderer over any `MonadPrettyFormat` monad -----
//
// `prettyM f w indent` runs Lean's `be` (Init/Data/Format/Basic.lean) in the caller's monad,
// through its `Monad` and `MonadPrettyFormat` dictionaries: each effect is bound to the next with
// the monad's `bind`, and the continuations are paps of the ported compiled lambdas below
// (`be._redArg._lam_N`, `pushGroup._redArg._lam_0`), never Rust closures. Work groups and items
// are Lean objects here (`WorkGroup`: its `FlattenAllowability` and items, its `FlattenBehavior`
// a scalar byte; `WorkItem`: format, indentation, active tags), as the compiled code builds them.

use crate::core_data::init::control::dict;
use lean_obj::Obj;
use lean_types::init::data::format::basic::{
    MonadPrettyFormat, SpaceResult as SpaceResultObj, WorkGroup, WorkItem,
};
use lean_types::init::prelude::Monad;

lean_obj::import! {
    pap fn p_be(w: Obj, inst: Obj, mpf: Obj) -> Closure = "l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg" / 4;
    pap fn p_be_lam_0(fla: Obj, flb: Obj, gs: Obj) -> Closure = "l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__0___boxed" / 4;
    pap fn p_be_lam_1(gs_with: Obj, is: Obj, w: Obj, inst: Obj, mpf: Obj) -> Closure = "l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__1" / 6;
    pap fn p_be_lam_2(indent: Obj, push_newline: Obj, bind: Obj, k: Obj) -> Closure = "l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__2___boxed" / 5;
    pap fn p_be_lam_3(f: Obj, a: Obj, bind: Obj, k: Obj) -> Closure = "l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__3" / 5;
    pap fn p_be_lam_4(w: Obj, inst: Obj, mpf: Obj, gs: Obj) -> Closure = "l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__4" / 5;
    pap fn p_be_lam_5(flb: Obj, is: Obj, gs: Obj, w: Obj, inst: Obj, mpf: Obj, bind: Obj) -> Closure = "l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__5___boxed" / 8;
    pap fn p_be_lam_6(break_here: Obj, w: Obj, inst: Obj, mpf: Obj, end_tags: Obj, tags: Obj, bind: Obj, push_output: Obj, space: Obj, default: Obj) -> Closure = "l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__6___boxed" / 11;
    pap fn p_be_lam_7(indent: Obj, mpf: Obj, bind: Obj, k1: Obj, k2: Obj) -> Closure = "l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__7___boxed" / 6;
    pap fn p_be_lam_8(mpf: Obj, tags: Obj, bind: Obj, k: Obj) -> Closure = "l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__8" / 5;
    pap fn p_be_lam_9(s: Obj, p: Obj, stop: Obj, indent: Obj, tags: Obj, is: Obj, fla: Obj, flb: Obj, gs: Obj, w: Obj, inst: Obj, mpf: Obj, bind: Obj, gs_with: Obj) -> Closure = "l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__9___boxed" / 15;
    pap fn p_be_lam_12(tags: Obj, f: Obj, indent: Obj, is: Obj, gs_with: Obj, w: Obj, inst: Obj, mpf: Obj) -> Closure = "l___private_Init_Data_Format_Basic_0__Std_Format_be___redArg___lam__12___boxed" / 9;
    pap fn p_push_group_lam_0(flb: Obj, items: Obj, w: Obj, gs: Obj, pure: Obj) -> Closure = "l___private_Init_Data_Format_Basic_0__Std_Format_pushGroup___redArg___lam__0___boxed" / 6;
}

/// The fields of a `MonadPrettyFormat` dictionary.
const PUSH_OUTPUT: usize = 0;
const PUSH_NEWLINE: usize = 1;
const CURR_COLUMN: usize = 2;
const START_TAG: usize = 3;
const END_TAGS: usize = 4;

/// `FlattenBehavior.allOrNone` as its byte.
const ALL_OR_NONE: u8 = 0;

/// `WorkItem.mk f indent activeTags`.
fn work_item(f: Obj, indent: Obj, tags: Obj) -> Obj {
    Obj::new_ctor(0, [f, indent, tags], 0).finish()
}

/// `WorkGroup.mk fla items flb`.
fn work_group(fla: Obj, items: Obj, flb: u8) -> Obj {
    Obj::new_ctor(0, [fla, items], 1).u8(0, flb).finish()
}

/// `FlattenAllowability.allow fits`.
fn allow(fits: bool) -> Obj {
    Obj::new_ctor(0, [], 1).u8(0, fits as u8).finish()
}

/// `FlattenAllowability.disallow`.
fn disallow() -> Obj {
    Obj::boxed(1)
}

/// `FlattenAllowability.shouldFlatten fla`: `allow true` only.
fn should_flatten(fla: &Obj) -> bool {
    fla.ctor().is_some_and(|c| c.u8(0) != 0)
}

/// `x :: xs`.
fn cons(x: Obj, xs: Obj) -> Obj {
    Obj::new_ctor(1, [x, xs], 0).finish()
}

/// The head and tail of a list cell, `None` for `[]`.
fn uncons(l: &Obj) -> Option<(Obj, Obj)> {
    l.ctor().map(|c| (c.field(0).clone(), c.field(1).clone()))
}

fn nat(o: &Obj) -> &Nat {
    Nat::cast_ref(o)
}

fn int_of(o: &Obj) -> &Int {
    Int::cast_ref(o)
}

/// `SpaceResult.mk space foundLine foundFlattenedHardLine`.
fn space_result(r: SpaceResult) -> Obj {
    Obj::new_ctor(0, [Nat::from_u64(r.space).into_obj()], 2)
        .u8(0, r.found_line as u8)
        .u8(1, r.found_flattened_hard_line as u8)
        .finish()
}

/// `spaceUptoLine' gs col w` over Lean's work groups, head first.
fn space_upto_line_list(gs: &Obj, col: u64, w: u64) -> SpaceResult {
    let (mut acc, mut w) = (0u64, w);
    let mut gs = gs.clone();
    while let Some((g, rest)) = uncons(&gs) {
        let c = g.ctor().expect("a work group");
        let flatten = should_flatten(c.field(0));
        let mut items = c.field(1).clone();
        while let Some((i, is)) = uncons(&items) {
            let ic = i.ctor().expect("a work item");
            let m = (w as i128 + col as i128) - int(int_of(ic.field(1)));
            let r = space_upto_line(Format::cast_ref(ic.field(0)), flatten, m, w);
            if r.space > w || r.found_line {
                return SpaceResult {
                    space: acc.saturating_add(r.space),
                    ..r
                };
            }
            acc += r.space;
            w -= r.space;
            items = is;
        }
        gs = rest;
    }
    SpaceResult {
        space: acc,
        ..Default::default()
    }
}

/// `spaceUptoLine' gs col w` (private).
#[lean_obj::lean_export("_private.Init.Data.Format.Basic.0.Std.Format.spaceUptoLine'")]
pub fn space_upto_line_prime(gs: List<WorkGroup>, col: Nat, w: Nat) -> SpaceResultObj {
    let col = col.to_u64().unwrap_or(u64::MAX);
    let w = w.to_u64().unwrap_or(u64::MAX);
    SpaceResultObj::from_obj(space_result(space_upto_line_list(gs.as_obj(), col, w)))
}

/// `Std.Format.prettyM f w indent` (`_redArg`): `be w` over one group, not flattened, holding `f`
/// at indentation `indent`.
#[lean_obj::lean_export("Std.Format.prettyM", erased = [0], red_arg(x1, x2, x3, x4, x5))]
pub fn pretty_m(
    f: Format,
    w: Nat,
    indent: Nat,
    inst: Monad<Obj>,
    mpf: MonadPrettyFormat<Obj>,
) -> Obj {
    let indent = Int::of_nat(&indent).into_obj();
    let item = work_item(f.into_obj(), indent, Obj::boxed(0));
    let g = work_group(disallow(), cons(item, Obj::boxed(0)), ALL_OR_NONE);
    be_obj(
        w.into_obj(),
        inst.into_obj(),
        mpf.into_obj(),
        cons(g, Obj::boxed(0)),
    )
}

/// `be w gs` (private): renders the head item of the head group, its effects bound to the rest.
#[lean_obj::lean_export("_private.Init.Data.Format.Basic.0.Std.Format.be", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn be_m(w: Nat, inst: Monad<Obj>, mpf: MonadPrettyFormat<Obj>, gs: List<WorkGroup>) -> Obj {
    be_obj(w.into_obj(), inst.into_obj(), mpf.into_obj(), gs.into_obj())
}

/// `pushGroup flb items gs w` (private).
#[lean_obj::lean_export("_private.Init.Data.Format.Basic.0.Std.Format.pushGroup", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5, x6), red_arg_boxed, repr(x1 = u8))]
pub fn push_group_m(
    flb: FlattenBehavior,
    items: List<WorkItem>,
    gs: List<WorkGroup>,
    w: Nat,
    inst: Monad<Obj>,
    mpf: MonadPrettyFormat<Obj>,
) -> Obj {
    push_group_obj(
        flb as u8,
        items.into_obj(),
        gs.into_obj(),
        w.into_obj(),
        inst.into_obj(),
        mpf.into_obj(),
    )
}

/// `pushGroup flb items gs w`: binds `currColumn` to `_lam_0`, which returns the new group on top
/// of `gs`.
fn push_group_obj(flb: u8, items: Obj, gs: Obj, w: Obj, inst: Obj, mpf: Obj) -> Obj {
    let k = p_push_group_lam_0(Obj::boxed(flb as usize), items, w, gs, dict::pure_fn(&inst));
    dict::app_bind(
        &dict::bind_fn(&inst),
        dict::proj(&mpf, CURR_COLUMN),
        k.into_obj(),
    )
}

/// `pushGroup`'s `_lam_0 flb items w gs pure k`: `pure ({ fla := .allow fits, flb, items } :: gs)`,
/// `fits` when the group, flattened if `allOrNone`, and the rest up to the next line fit in
/// `w - k`, with no hard line break inside.
#[lean_obj::lean_export(
    "_private.Init.Data.Format.Basic.0.Std.Format.pushGroup._redArg._lam_0",
    boxed
)]
pub fn push_group_m_lam_0(flb: u8, items: Obj, w: &Obj, gs: Obj, pure: Obj, k: Obj) -> Obj {
    let col = nat(&k).to_u64().unwrap_or(u64::MAX);
    let wk = nat(w).sub(nat(&k)).to_u64().unwrap_or(u64::MAX);
    let trial = work_group(allow(flb == ALL_OR_NONE), items.clone(), flb);
    let r = space_upto_line_list(&cons(trial, Obj::boxed(0)), col, wk);
    let r2 = merge(wk, r, |w2| space_upto_line_list(&gs, col, w2));
    let fits = !r.found_flattened_hard_line && r2.space <= wk;
    dict::app_pure(&pure, cons(work_group(allow(fits), items, flb), gs))
}

/// `be w gs` over objects.
fn be_obj(w: Obj, inst: Obj, mpf: Obj, gs: Obj) -> Obj {
    let mut gs = gs;
    loop {
        let Some((g, rest)) = uncons(&gs) else {
            return dict::pure(&inst, dict::unit());
        };
        let gc = g.ctor().expect("a work group");
        let Some((i, is)) = uncons(gc.field(1)) else {
            gs = rest;
            continue;
        };
        let fla = gc.field(0).clone();
        let flb = gc.u8(0);
        let ic = i.ctor().expect("a work item");
        let (f, indent, tags) = (
            ic.field(0).clone(),
            ic.field(1).clone(),
            ic.field(2).clone(),
        );
        let bind = dict::bind_fn(&inst);
        // `gs' is'`: `{ g with items := is' } :: gs`.
        let with = |is: Obj| be_lam_0(fla.clone(), flb, rest.clone(), is);
        let gs_with = || p_be_lam_0(fla.clone(), Obj::boxed(flb as usize), rest.clone()).into_obj();
        let then_be =
            || p_be_lam_1(gs_with(), is.clone(), w.clone(), inst.clone(), mpf.clone()).into_obj();
        let end_tags = || dict::proj(&mpf, END_TAGS);
        let to_nat = |o: &Obj| int_of(o).to_nat().into_obj();
        match Format::cast_ref(&f).view() {
            FormatView::Nil => {
                let x = dict::app1(&end_tags(), tags);
                return dict::app_bind(&bind, x, then_be());
            }
            FormatView::Tag { a0, a1 } => {
                let k = p_be_lam_12(
                    tags,
                    a1.clone().into_obj(),
                    indent,
                    is,
                    gs_with(),
                    w,
                    inst,
                    mpf.clone(),
                );
                let x = dict::app1(&dict::proj(&mpf, START_TAG), a0.clone().into_obj());
                return dict::app_bind(&bind, x, k.into_obj());
            }
            FormatView::Append { a0, a1 } => {
                let second = work_item(a1.clone().into_obj(), indent.clone(), tags);
                let first = work_item(a0.clone().into_obj(), indent, Obj::boxed(0));
                gs = with(cons(first, cons(second, is)));
            }
            FormatView::Nest { indent: n, f: f2 } => {
                let indent = int_of(&indent).add(n).into_obj();
                gs = with(cons(work_item(f2.clone().into_obj(), indent, tags), is));
            }
            FormatView::Text { a0 } => {
                let s = a0.as_str();
                return match s.find('\n') {
                    None => {
                        let k = p_be_lam_3(end_tags(), tags, bind.clone(), then_be());
                        let x = dict::app1(&dict::proj(&mpf, PUSH_OUTPUT), a0.clone().into_obj());
                        dict::app_bind(&bind, x, k.into_obj())
                    }
                    Some(p) => {
                        let k = p_be_lam_9(
                            a0.clone().into_obj(),
                            Nat::from_u64(p as u64).into_obj(),
                            Nat::from_u64(s.len() as u64).into_obj(),
                            indent.clone(),
                            tags,
                            is,
                            fla.clone(),
                            Obj::boxed(flb as usize),
                            rest.clone(),
                            w,
                            inst,
                            mpf.clone(),
                            bind.clone(),
                            gs_with(),
                        );
                        let k = p_be_lam_2(
                            indent,
                            dict::proj(&mpf, PUSH_NEWLINE),
                            bind.clone(),
                            k.into_obj(),
                        );
                        let x = dict::app1(
                            &dict::proj(&mpf, PUSH_OUTPUT),
                            LString::new(&s[..p]).into_obj(),
                        );
                        dict::app_bind(&bind, x, k.into_obj())
                    }
                };
            }
            FormatView::Line => {
                if flb == ALL_OR_NONE {
                    let k = p_be_lam_3(end_tags(), tags, bind.clone(), then_be());
                    let x = if should_flatten(&fla) {
                        dict::app1(&dict::proj(&mpf, PUSH_OUTPUT), LString::new(" ").into_obj())
                    } else {
                        dict::app1(&dict::proj(&mpf, PUSH_NEWLINE), to_nat(&indent))
                    };
                    return dict::app_bind(&bind, x, k.into_obj());
                }
                // `fill`: `breakHere`, unless the next item fits after a space too.
                let k = p_be_lam_5(
                    Obj::boxed(flb as usize),
                    is.clone(),
                    rest.clone(),
                    w.clone(),
                    inst.clone(),
                    mpf.clone(),
                    bind.clone(),
                );
                let k = p_be_lam_3(end_tags(), tags.clone(), bind.clone(), k.into_obj());
                let x = dict::app1(&dict::proj(&mpf, PUSH_NEWLINE), to_nat(&indent));
                let break_here = dict::app_bind(&bind, x, k.into_obj());
                if !should_flatten(&fla) {
                    return break_here;
                }
                let default = dict::pure(&inst, dict::unit());
                let k = p_be_lam_6(
                    break_here,
                    w.clone(),
                    inst.clone(),
                    mpf.clone(),
                    end_tags(),
                    tags,
                    bind.clone(),
                    dict::proj(&mpf, PUSH_OUTPUT),
                    LString::new(" ").into_obj(),
                    default,
                );
                let w1 = nat(&w).sub(&Nat::small(1)).into_obj();
                let x = push_group_obj(flb, is, rest, w1, inst, mpf);
                return dict::app_bind(&bind, x, k.into_obj());
            }
            FormatView::Align { force } => {
                let then = then_be();
                if should_flatten(&fla) && !force {
                    let x = dict::app1(&end_tags(), tags);
                    return dict::app_bind(&bind, x, then);
                }
                let k = p_be_lam_8(mpf.clone(), tags, bind.clone(), then);
                let k = k.into_obj();
                let k = p_be_lam_7(indent, mpf.clone(), bind.clone(), k.clone(), k);
                return dict::app_bind(&bind, dict::proj(&mpf, CURR_COLUMN), k.into_obj());
            }
            FormatView::Group { a0, behavior } => {
                let item = work_item(a0.clone().into_obj(), indent, tags);
                if should_flatten(&fla) {
                    gs = with(cons(item, is));
                    continue;
                }
                let gs2 = with(is);
                let x = push_group_obj(
                    behavior as u8,
                    cons(item, Obj::boxed(0)),
                    gs2,
                    w.clone(),
                    inst.clone(),
                    mpf.clone(),
                );
                return dict::app_bind(&bind, x, p_be(w, inst, mpf).into_obj());
            }
            _ => unreachable!("a Format constructor"),
        }
    }
}

/// `be`'s `_lam_0 fla flb gs is'`: `{ fla, flb, items := is' } :: gs`.
#[lean_obj::lean_export(
    "_private.Init.Data.Format.Basic.0.Std.Format.be._redArg._lam_0",
    boxed
)]
pub fn be_lam_0(fla: Obj, flb: u8, gs: Obj, is: Obj) -> Obj {
    cons(work_group(fla, is, flb), gs)
}

/// `be`'s `_lam_1 gs' is w _`: `be w (gs' is)`.
#[lean_obj::lean_export("_private.Init.Data.Format.Basic.0.Std.Format.be._redArg._lam_1")]
pub fn be_lam_1(gs_with: Obj, is: Obj, w: Obj, inst: Obj, mpf: Obj, _unit: Obj) -> Obj {
    be_obj(w, inst, mpf, dict::app1(&gs_with, is))
}

/// `be`'s `_lam_2 indent pushNewline bind k _`: `pushNewline indent.toNat >>= k`.
#[lean_obj::lean_export(
    "_private.Init.Data.Format.Basic.0.Std.Format.be._redArg._lam_2",
    boxed
)]
pub fn be_lam_2(indent: &Obj, push_newline: Obj, bind: Obj, k: Obj, _unit: Obj) -> Obj {
    let x = dict::app1(&push_newline, int_of(indent).to_nat().into_obj());
    dict::app_bind(&bind, x, k)
}

/// `be`'s `_lam_3 f a bind k _`: `f a >>= k`.
#[lean_obj::lean_export("_private.Init.Data.Format.Basic.0.Std.Format.be._redArg._lam_3")]
pub fn be_lam_3(f: Obj, a: Obj, bind: Obj, k: Obj, _unit: Obj) -> Obj {
    dict::app_bind(&bind, dict::app1(&f, a), k)
}

/// `be`'s `_lam_4 w gs _`: `be w gs`.
#[lean_obj::lean_export("_private.Init.Data.Format.Basic.0.Std.Format.be._redArg._lam_4")]
pub fn be_lam_4(w: Obj, inst: Obj, mpf: Obj, gs: Obj, _unit: Obj) -> Obj {
    be_obj(w, inst, mpf, gs)
}

/// `be`'s `_lam_5 flb is gs w bind _`: `pushGroup flb is gs w >>= be w`.
#[lean_obj::lean_export(
    "_private.Init.Data.Format.Basic.0.Std.Format.be._redArg._lam_5",
    boxed
)]
pub fn be_lam_5(
    flb: u8,
    is: Obj,
    gs: Obj,
    w: Obj,
    inst: Obj,
    mpf: Obj,
    bind: Obj,
    _unit: Obj,
) -> Obj {
    let x = push_group_obj(flb, is, gs, w.clone(), inst.clone(), mpf.clone());
    dict::app_bind(&bind, x, p_be(w, inst, mpf).into_obj())
}

/// `be`'s `_lam_6 breakHere w … gs'`: after a `fill` line's trial group, a space and the rest
/// when the group still fits, else `breakHere`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Init.Data.Format.Basic.0.Std.Format.be._redArg._lam_6",
    boxed
)]
pub fn be_lam_6(
    break_here: &Obj,
    w: Obj,
    inst: Obj,
    mpf: Obj,
    end_tags: Obj,
    tags: Obj,
    bind: Obj,
    push_output: Obj,
    space: Obj,
    default: &Obj,
    gs: Obj,
) -> Obj {
    let Some((g, _)) = uncons(&gs) else {
        return lean_obj::lean_h::panic_fn_borrowed(default, LString::new("unreachable"));
    };
    if !should_flatten(g.ctor().expect("a work group").field(0)) {
        return break_here.clone();
    }
    let k = p_be_lam_4(w, inst, mpf, gs);
    let k = p_be_lam_3(end_tags, tags, bind.clone(), k.into_obj());
    dict::app_bind(&bind, dict::app1(&push_output, space), k.into_obj())
}

/// `be`'s `_lam_7 indent bind k₁ k₂ col`: at column `col`, spaces up to `indent` then `k₂`, or a
/// new line then `k₁`.
#[lean_obj::lean_export(
    "_private.Init.Data.Format.Basic.0.Std.Format.be._redArg._lam_7",
    boxed
)]
pub fn be_lam_7(indent: &Obj, mpf: Obj, bind: Obj, k1: Obj, k2: Obj, col: Obj) -> Obj {
    let col = Int::of_nat(nat(&col));
    let indent = int_of(indent);
    if col < *indent {
        let n = indent.sub(&col).to_nat().to_u64().unwrap_or(u64::MAX);
        let spaces = LString::new(&" ".repeat(n as usize)).into_obj();
        let x = dict::app1(&dict::proj(&mpf, PUSH_OUTPUT), spaces);
        dict::app_bind(&bind, x, k2)
    } else {
        let x = dict::app1(&dict::proj(&mpf, PUSH_NEWLINE), indent.to_nat().into_obj());
        dict::app_bind(&bind, x, k1)
    }
}

/// `be`'s `_lam_8 tags bind k _`: `endTags tags >>= k`.
#[lean_obj::lean_export("_private.Init.Data.Format.Basic.0.Std.Format.be._redArg._lam_8")]
pub fn be_lam_8(mpf: Obj, tags: Obj, bind: Obj, k: Obj, _unit: Obj) -> Obj {
    let x = dict::app1(&dict::proj(&mpf, END_TAGS), tags);
    dict::app_bind(&bind, x, k)
}

/// `be`'s `_lam_9 s p stop … _`: after a text's hard line break, its rest as the next item, the
/// group re-measured unless it is `disallow`.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Init.Data.Format.Basic.0.Std.Format.be._redArg._lam_9",
    boxed
)]
pub fn be_lam_9(
    s: &Obj,
    p: &Obj,
    stop: &Obj,
    indent: Obj,
    tags: Obj,
    is: Obj,
    fla: &Obj,
    flb: u8,
    gs: Obj,
    w: Obj,
    inst: Obj,
    mpf: Obj,
    bind: Obj,
    gs_with: Obj,
    _unit: Obj,
) -> Obj {
    let s = LString::cast_ref(s).as_str();
    let p = nat(p).to_u64().unwrap_or(u64::MAX) as usize;
    let stop = nat(stop).to_u64().unwrap_or(u64::MAX) as usize;
    let next = p + s[p..].chars().next().map_or(1, char::len_utf8);
    let rest = text(s.get(next..stop).unwrap_or(""));
    let is = cons(work_item(rest.into_obj(), indent, tags), is);
    if fla.is_scalar() {
        // `disallow`: no flattening after a hard line break outside a group.
        return be_obj(w, inst, mpf, dict::app1(&gs_with, is));
    }
    let x = push_group_obj(flb, is, gs, w.clone(), inst.clone(), mpf.clone());
    dict::app_bind(&bind, x, p_be(w, inst, mpf).into_obj())
}

/// `be`'s `_lam_12 tags f indent is gs' w _`: after `startTag`, `f` with one more active tag.
#[allow(clippy::too_many_arguments)]
#[lean_obj::lean_export(
    "_private.Init.Data.Format.Basic.0.Std.Format.be._redArg._lam_12",
    boxed
)]
pub fn be_lam_12(
    tags: &Obj,
    f: Obj,
    indent: Obj,
    is: Obj,
    gs_with: Obj,
    w: Obj,
    inst: Obj,
    mpf: Obj,
    _unit: Obj,
) -> Obj {
    let tags = nat(tags).add(&Nat::small(1)).into_obj();
    let is = cons(work_item(f, indent, tags), is);
    be_obj(w, inst, mpf, dict::app1(&gs_with, is))
}

/// `Std.Format.joinSep xs sep`: the elements' formats, `sep` between them (`nil` for none).
#[lean_obj::lean_export("Std.Format.joinSep", erased = [0], red_arg(x1, x2, x3))]
pub fn join_sep(inst: ToFormat<lean_obj::Obj>, xs: List<lean_obj::Obj>, sep: Format) -> Format {
    let mut it = xs.iter();
    let Some(first) = it.next() else {
        return Format::nil();
    };
    it.fold(format_with(&inst, first), |acc, x| {
        Format::append(Format::append(acc, sep.clone()), format_with(&inst, x))
    })
}

/// `Std.instToFormatFormat`'s `format f` (`_lam_0`): `f`.
#[lean_obj::lean_export("Std.instToFormatFormat._lam_0", boxed)]
pub fn inst_to_format_format_lam(f: &lean_obj::Obj) -> lean_obj::Obj {
    f.clone()
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{nat, obj};
    lean_obj::import! {
        pap fn p_l_std_format_instappend_lam_0_0() -> lean_obj::closure::Closure = "l_Std_Format_instAppend___lam__0" / 2;
        pap fn p_l_std_format_instcoestring_lam_0_0() -> lean_obj::closure::Closure = "l_Std_Format_instCoeString___lam__0" / 1;
        pap fn p_l_std_insttoformatformat_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Std_instToFormatFormat___lam__0___boxed" / 1;
        pap fn p_l_std_insttoformatstring_lam_0_0() -> lean_obj::closure::Closure = "l_Std_instToFormatString___lam__0" / 1;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Format.defIndent", module = "Init.Data.Format.Basic")] pub c_l_std_format_defindent "Std.Format.defIndent" = { nat(2) } }
    /// `Std.Format.defUnicode`
    #[lean_obj::lean_export("Std.Format.defUnicode", module = "Init.Data.Format.Basic")]
    pub fn c_l_std_format_defunicode() -> u8 {
        1u8
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Format.instAppend", module = "Init.Data.Format.Basic")] pub c_l_std_format_instappend "Std.Format.instAppend" = { obj(p_l_std_format_instappend_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.Format.instCoeString", module = "Init.Data.Format.Basic")] pub c_l_std_format_instcoestring "Std.Format.instCoeString" = { obj(p_l_std_format_instcoestring_lam_0_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.instToFormatFormat", module = "Init.Data.Format.Basic")] pub c_l_std_insttoformatformat "Std.instToFormatFormat" = { obj(p_l_std_insttoformatformat_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Std.instToFormatString", module = "Init.Data.Format.Basic")] pub c_l_std_insttoformatstring "Std.instToFormatString" = { obj(p_l_std_insttoformatstring_lam_0_0()) } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "basic/derived.rs"]
pub mod derived;
