//! Port of Lean v4.35.0's `src/Lean/DocString/Formatter.lean` (Copyright Lean FRO, LLC, Apache
//! 2.0): `versoSyntaxToString`, which prints Verso syntax (`Lean.Doc.Syntax.*`) back as source text,
//! and `document.formatter`, the formatter of a parsed Verso document.

#![forbid(unsafe_code)]

use crate::pp::formatter as f;
use lean_obj::{LString, Obj, Value};
use lean_types::init::data::format::basic::{Format, FormatApi as _};
use lean_types::init::prelude::{Name, Syntax, SyntaxView};
use lean_types::lean::exception::Exception;
use lean_types::monad::FormatterM;
use lean_types::prelude::*;

/// A dotted name.
fn qn(dotted: &str) -> Name {
    dotted
        .split('.')
        .fold(Name::anonymous(), |p, x| Name::str(p, LString::new(x)))
}

/// `toString stx` (`instToStringSyntax`).
fn stx_string(stx: &Syntax) -> String {
    let f = lean_obj::closure::Closure::cast_ref(
        slean_init::lean_globals::init::data::format::syntax::INST_TO_STRING
            .get()
            .as_obj(),
    )
    .clone();
    LString::from_obj(f.apply1(stx.clone().into_obj()))
        .as_str()
        .to_string()
}

/// Whether `stx` is a node of kind `k`.
fn is_node_of(stx: &Syntax, k: &Name) -> bool {
    matches!(stx.view(), SyntaxView::Node { kind, .. } if kind == k)
}

/// `atomString stx`: the atom under single-child nodes.
fn atom_string(stx: &Syntax) -> String {
    match stx.view() {
        SyntaxView::Node { args, .. } if args.len() == 1 => {
            atom_string(args.iter().next().expect("one argument"))
        }
        SyntaxView::Atom { val, .. } => val.as_str().to_string(),
        _ => format!("NON-ATOM {}", stx_string(stx)),
    }
}

/// `identString stx`: the identifier under single-child nodes, as `toString` prints it.
fn ident_string(stx: &Syntax) -> String {
    match stx.view() {
        SyntaxView::Node { args, .. } if args.len() == 1 => {
            ident_string(args.iter().next().expect("one argument"))
        }
        SyntaxView::Ident { val, .. } => {
            slean_init::core_data::init::data::to_string::name::name_to_string(val.clone(), true)
                .as_str()
                .to_string()
        }
        _ => format!("NON-IDENT {}", stx_string(stx)),
    }
}

/// `(Syntax.decodeStrLit (atomString s)).getD ""`.
fn str_lit(stx: &Syntax) -> String {
    slean_init::core_data::init::meta::defs::decode_str_lit(LString::new(&atom_string(stx)))
        .get()
        .map(|s| s.as_str().to_string())
        .unwrap_or_default()
}

/// `TSyntax.getNat`: a numeric literal's value, 0 when it is not one.
fn get_nat(stx: &Syntax) -> usize {
    match stx.view() {
        SyntaxView::Node { kind, args, .. } if *kind == qn("num") && args.len() == 1 => {
            match args.iter().next().expect("one argument").view() {
                SyntaxView::Atom { val, .. } => {
                    slean_init::core_data::init::meta::defs::decode_nat_lit_val_q(val)
                        .get()
                        .and_then(|n| n.to_small())
                        .unwrap_or(0)
                }
                _ => 0,
            }
        }
        _ => 0,
    }
}

/// The node `stx` of kind `Lean.Doc.Syntax.k` with `n` arguments, as a quotation pattern
/// matches it, and its arguments.
fn node_of(stx: &Syntax, k: &str, n: usize) -> Option<Vec<Syntax>> {
    match stx.view() {
        SyntaxView::Node { kind, args, .. }
            if *kind == qn(&format!("Lean.Doc.Syntax.{k}")) && args.len() == n =>
        {
            Some(args.iter().cloned().collect())
        }
        _ => None,
    }
}

/// The arguments of a null node (a `$xs*` splice).
fn splice(stx: &Syntax) -> Vec<Syntax> {
    match stx.view() {
        SyntaxView::Node { args, .. } => args.iter().cloned().collect(),
        _ => Vec::new(),
    }
}

/// `versoSyntaxToString'`'s reader (the indentation) and state (the text so far).
struct Printer {
    out: String,
}

impl Printer {
    fn out(&mut self, s: &str) {
        self.out.push_str(s);
    }

    /// `startBlock`: indents after a newline.
    fn start_block(&mut self, i: usize) {
        if self.out.ends_with('\n') {
            self.out.push_str(&" ".repeat(i));
        }
    }

    /// `endBlock`: ends the block with a blank line.
    fn end_block(&mut self) {
        if self.out.ends_with("\n\n") {
        } else if self.out.ends_with('\n') {
            self.out.push('\n');
        } else {
            self.out.push_str("\n\n");
        }
    }

    /// The arguments of a role, code block, directive or command, each after a space.
    fn args(&mut self, args: &Syntax, i: usize) {
        for a in splice(args) {
            self.out(" ");
            self.print(&a, i);
        }
    }

    /// `versoSyntaxToString' stx` at indentation `i`.
    fn print(&mut self, stx: &Syntax, i: usize) {
        if is_node_of(stx, &crate::parser::safe::basic::null_kind()) {
            for a in splice(stx) {
                self.print(&a, i);
            }
            return;
        }
        if let Some(a) = node_of(stx, "arg_str", 1).or_else(|| node_of(stx, "arg_num", 1)) {
            self.out(&atom_string(&a[0]));
        } else if let Some(a) = node_of(stx, "arg_ident", 1) {
            self.out(&ident_string(&a[0]));
        } else if let Some((x, v)) = node_of(stx, "named", 5)
            .map(|a| (a[1].clone(), a[3].clone()))
            .or_else(|| node_of(stx, "named_no_paren", 3).map(|a| (a[0].clone(), a[2].clone())))
        {
            self.out("(");
            self.out(&ident_string(&x));
            self.out(" := ");
            self.print(&v, i);
            self.out(")");
        } else if let Some(a) = node_of(stx, "flag_on", 2).or_else(|| node_of(stx, "flag_off", 2)) {
            self.out(&atom_string(&a[0]));
            self.out(&ident_string(&a[1]));
        } else if let Some(a) = node_of(stx, "anon", 1) {
            self.print(&a[0], i);
        } else if let Some(a) = node_of(stx, "text", 1) {
            self.out(&str_lit(&a[0]));
        } else if let Some(a) = node_of(stx, "emph", 3).or_else(|| node_of(stx, "bold", 3)) {
            self.out(&atom_string(&a[0]));
            self.print(&a[1], i);
            self.out(&atom_string(&a[2]));
        } else if let Some(a) = node_of(stx, "link", 4) {
            self.out(&atom_string(&a[0]));
            self.print(&a[1], i);
            self.out(&atom_string(&a[2]));
            self.print(&a[3], i);
        } else if let Some(a) = node_of(stx, "image", 4) {
            self.out(&atom_string(&a[0]));
            self.out(&str_lit(&a[1]));
            self.out(&atom_string(&a[2]));
            self.print(&a[3], i);
        } else if let Some(a) = node_of(stx, "role", 7) {
            self.out("{");
            self.out(&ident_string(&a[1]));
            self.args(&a[2], i);
            self.out("}[");
            self.print(&a[5], i);
            self.out("]");
        } else if let Some(a) = node_of(stx, "code", 3)
            .or_else(|| node_of(stx, "footnote", 3))
            .or_else(|| node_of(stx, "ref", 3))
            .or_else(|| node_of(stx, "url", 3))
        {
            self.out(&atom_string(&a[0]));
            self.out(&str_lit(&a[1]));
            self.out(&atom_string(&a[2]));
        } else if let Some(a) = node_of(stx, "linebreak", 2) {
            self.out(&str_lit(&a[1]));
        } else if let Some((tk1, c)) = node_of(stx, "inline_math", 2)
            .or_else(|| node_of(stx, "display_math", 2))
            .and_then(|a| node_of(&a[1], "code", 3).map(|c| (a[0].clone(), c)))
        {
            self.out(&atom_string(&tk1));
            self.out(&atom_string(&c[0]));
            self.out(&str_lit(&c[1]));
            self.out(&atom_string(&c[2]));
        } else if let Some(a) = node_of(stx, "header", 6) {
            self.out(&format!("{} ", "#".repeat(get_nat(&a[1]) + 1)));
            self.print(&a[4], i);
            self.end_block();
        } else if let Some(a) = node_of(stx, "para", 3) {
            self.start_block(i);
            self.print(&a[1], i);
            self.end_block();
        } else if let Some(a) = node_of(stx, "ul", 3) {
            self.start_block(i);
            for item in splice(&a[1]) {
                if let Some(li) = node_of(&item, "li", 2) {
                    self.out("* ");
                    self.print(&li[1], i + 2);
                    self.end_block();
                }
            }
            self.end_block();
        } else if let Some(a) = node_of(stx, "ol", 6) {
            self.start_block(i);
            let mut n = get_nat(&a[1]);
            for item in splice(&a[4]) {
                if let Some(li) = node_of(&item, "li", 2) {
                    self.out(&format!("{n}. "));
                    self.print(&li[1], i + 2);
                    self.end_block();
                    n += 1;
                }
            }
            self.end_block();
        } else if let Some(a) = node_of(stx, "blockquote", 2) {
            self.start_block(i);
            self.out("> ");
            self.print(&a[1], i + 2);
            self.end_block();
        } else if let Some((a, name)) = node_of(stx, "codeblock", 5).and_then(|a| {
            let opt = splice(&a[1]);
            (opt.len() == 2).then(|| (a, opt))
        }) {
            self.start_block(i);
            self.out(&atom_string(&a[0]));
            self.out(&ident_string(&name[0]));
            self.args(&name[1], i);
            self.out("\n");
            let pad = " ".repeat(i);
            let code = str_lit(&a[3])
                .split('\n')
                .map(|l| format!("{pad}{l}"))
                .collect::<Vec<_>>()
                .join("\n");
            self.out(&code);
            self.out(&pad);
            self.out(&atom_string(&a[4]));
            self.end_block();
        } else if let Some(a) = node_of(stx, "directive", 6) {
            self.start_block(i);
            self.out(&atom_string(&a[0]));
            self.out(" ");
            self.out(&ident_string(&a[1]));
            self.args(&a[2], i);
            self.out("\n");
            self.print(&a[4], i);
            self.out(&" ".repeat(i));
            self.out(&atom_string(&a[5]));
            self.end_block();
        } else if let Some(a) = node_of(stx, "command", 4) {
            self.start_block(i);
            self.out("{");
            self.out(&ident_string(&a[1]));
            self.args(&a[2], i);
            self.out("}");
            self.end_block();
        } else {
            self.out(&stx_string(stx));
        }
    }
}

/// `versoSyntaxToString stx`.
pub fn verso_syntax_to_string(stx: &Syntax) -> String {
    let mut p = Printer { out: String::new() };
    p.print(stx, 0);
    p.out
}

/// `formatMetadata`: a metadata block's fields between its `%%%` lines.
fn format_metadata(m: &mut FormatterM<'_>) -> Result<Obj, Exception> {
    f::visit_args_with(m, |m| {
        f::push_line(m)?;
        f::visit_atom(m, Name::anonymous())?;
        f::push_line(m)?;
        crate::parser::gen_pp_doc_parser::lean_doc_parser_metadata_contents_formatter(m)?;
        f::push_line(m)?;
        f::visit_atom(m, Name::anonymous())
    })
}

/// `document.formatter`: each block printed back as Verso text, a metadata block formatted as
/// its fields.
#[lean_obj::lean_export("Lean.Doc.Parser.document.formatter", boxed, types(ret = "()"))]
pub fn document_formatter(m: &mut FormatterM<'_>) -> Result<Obj, Exception> {
    f::concat_with(m, |m| {
        let n = crate::parser::safe::basic::node_args(&f::get_cur(m)).len();
        f::visit_args_with(m, |m| {
            for _ in 0..n {
                let blk = f::get_cur(m);
                if is_node_of(&blk, &qn("Lean.Doc.Syntax.metadata_block")) {
                    format_metadata(m)?;
                } else {
                    f::push(m, Format::text(LString::new(&verso_syntax_to_string(&blk))))?;
                    f::go_left(m);
                }
            }
            Ok(Obj::boxed(0))
        })
    })
}
