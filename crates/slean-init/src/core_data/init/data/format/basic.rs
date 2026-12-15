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
pub fn def_width() -> Nat {
    Nat::small(120)
}

/// `Std.Format.fill f`: a group that breaks only the lines that do not fit.
pub fn fill(f: Format) -> Format {
    Format::group(f, FlattenBehavior::Fill)
}

/// `Std.Format.bracket l f r`: `l ++ f ++ r` nested by `l`'s length, in a group.
pub fn bracket(l: LString, f: Format, r: LString) -> Format {
    let n = l.utf8_len();
    let body = Format::append(Format::append(Format::text(l), f), Format::text(r));
    Format::group(
        Format::nest(Int::from_i64(n as i64), body),
        FlattenBehavior::AllOrNone,
    )
}

/// `Std.Format.paren f`.
pub fn paren(f: Format) -> Format {
    bracket(LString::new("("), f, LString::new(")"))
}

/// `Std.Format.sbracket f`.
pub fn sbracket(f: Format) -> Format {
    bracket(LString::new("["), f, LString::new("]"))
}

/// `Std.Format.bracketFill l f r`: `bracket` as a fill group.
pub fn bracket_fill(l: LString, f: Format, r: LString) -> Format {
    let n = l.utf8_len();
    let body = Format::append(Format::append(Format::text(l), f), Format::text(r));
    fill(Format::nest(Int::from_i64(n as i64), body))
}

/// `Std.Format.nestD f`: nested by the default indentation, 2.
pub fn nest_d(f: Format) -> Format {
    Format::nest(Int::from_i64(2), f)
}

/// `Std.Format.indentD f`: `nestD (line ++ f)`.
pub fn indent_d(f: Format) -> Format {
    nest_d(Format::append(Format::line(), f))
}

/// `Std.Format.join xs`: `xs.foldl (· ++ ·) ""`.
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
fn to_nat(i: i128) -> u64 {
    if i <= 0 {
        0
    } else {
        i.min(u64::MAX as i128) as u64
    }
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
                        space: to_nat(m - w as i128),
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

/// `WorkItem` (its `activeTags` only matter to a monad with tags; `pretty`'s ignores them).
#[derive(Clone)]
struct Item {
    f: Format,
    indent: i128,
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

/// `pretty`'s `State` and its `MonadPrettyFormat` instance.
struct State {
    out: String,
    column: u64,
}

impl State {
    fn push_output(&mut self, s: &str) {
        self.out.push_str(s);
        self.column += s.chars().count() as u64;
    }

    fn push_newline(&mut self, indent: u64) {
        self.out.push('\n');
        self.out.extend(std::iter::repeat_n(' ', indent as usize));
        self.column = indent;
    }
}

/// `be w gs`.
fn be(w: u64, mut gs: Vec<Group>, st: &mut State) {
    loop {
        let Some(top) = gs.last_mut() else {
            return;
        };
        let Some(i) = top.items.pop() else {
            gs.pop();
            continue;
        };
        let (fla, flb) = (top.fla, top.flb);
        match i.f.view() {
            FormatView::Nil => {}
            FormatView::Tag { a1, .. } => top.items.push(Item {
                f: a1.clone(),
                indent: i.indent,
            }),
            FormatView::Append { a0, a1 } => {
                top.items.push(Item {
                    f: a1.clone(),
                    indent: i.indent,
                });
                top.items.push(Item {
                    f: a0.clone(),
                    indent: i.indent,
                });
            }
            FormatView::Nest { indent, f } => top.items.push(Item {
                f: f.clone(),
                indent: i.indent + int(indent),
            }),
            FormatView::Text { a0 } => {
                let s = a0.as_str();
                match s.find('\n') {
                    None => st.push_output(s),
                    Some(p) => {
                        st.push_output(&s[..p]);
                        st.push_newline(to_nat(i.indent));
                        top.items.push(Item {
                            f: text(&s[p + 1..]),
                            indent: i.indent,
                        });
                        if fla != Fla::Disallow {
                            let g = gs.pop().expect("the current group");
                            push_group(flb, g.items, &mut gs, w, st.column);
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
                            st.column,
                        );
                        if trial.should_flatten() {
                            st.push_output(" ");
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
                    push_group(FlattenBehavior::Fill, items, &mut gs, w, st.column);
                }
            },
            FormatView::Align { force } => {
                if !(fla.should_flatten() && !force) {
                    let k = st.column;
                    if (k as i128) < i.indent {
                        let n = to_nat(i.indent - k as i128);
                        st.push_output(&" ".repeat(n as usize));
                    } else {
                        st.push_newline(to_nat(i.indent));
                    }
                }
            }
            FormatView::Group { a0, behavior } => {
                let item = Item {
                    f: a0.clone(),
                    indent: i.indent,
                };
                if fla.should_flatten() {
                    top.items.push(item);
                } else {
                    push_group(behavior, vec![item], &mut gs, w, st.column);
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
pub fn pretty(f: Format, width: &Nat, indent: Nat, column: Nat) -> LString {
    let w = width.to_u64().unwrap_or(u64::MAX);
    let mut st = State {
        out: String::new(),
        column: column.to_u64().unwrap_or(u64::MAX),
    };
    let indent = indent.to_u64().map_or(i128::from(i64::MAX), i128::from);
    be(
        w,
        vec![Group {
            fla: Fla::Disallow,
            flb: FlattenBehavior::AllOrNone,
            items: vec![Item { f, indent }],
        }],
        &mut st,
    );
    LString::new(&st.out)
}

// ----- Compiled lambdas of Init.Data.Format.Basic's instances (untyped) -----

/// `Format.instAppend`'s `append a b` (`_lam_0`).
pub fn format_inst_append_lam(a: lean_obj::Obj, b: lean_obj::Obj) -> lean_obj::Obj {
    Format::append(Format::from_obj(a), Format::from_obj(b)).into_obj()
}

/// `Format.instCoeString`'s `coe s` (`_lam_0`): `Format.text s`.
pub fn format_inst_coe_string_lam(s: lean_obj::Obj) -> lean_obj::Obj {
    Format::text(LString::from_obj(s)).into_obj()
}

/// `instToFormatString`'s `format s` (`_lam_0`): `Format.text s`.
pub fn inst_to_format_string_lam(s: lean_obj::Obj) -> lean_obj::Obj {
    Format::text(LString::from_obj(s)).into_obj()
}
