//! A port of Lean's fast header parser (`Lean.parseImports'`, `src/Lean/Elab/ParseImportsFast.lean`
//! in Lean v4.36.0), which Lake uses to read a module's imports without running Lean. The port
//! keeps its exact behavior, including its edge cases, so that slean resolves the same imports as
//! Lake.

use super::hash::{
    ID_BEGIN_ESCAPE, ID_END_ESCAPE, Name, is_id_first, is_letter_like, is_sub_script_alnum,
};

/// One `import` of a module header (`Lean.Import`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Import {
    pub module: Name,
    /// `import all`.
    pub import_all: bool,
    /// Whether importers of this module see the import (`public import`, or any import outside
    /// the module system).
    pub is_exported: bool,
    /// `meta import`.
    pub is_meta: bool,
}

impl Import {
    fn plain(module: Name) -> Import {
        Import {
            module,
            import_all: false,
            is_exported: true,
            is_meta: false,
        }
    }
}

/// A module header (`Lean.ModuleHeader`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Header {
    pub imports: Vec<Import>,
    pub is_module: bool,
}

#[derive(Clone)]
struct State {
    imports: Vec<Import>,
    pos: usize,
    bad_modifier: bool,
    error: Option<String>,
    is_module: bool,
    is_meta: bool,
    is_exported: bool,
    import_all: bool,
}

struct P<'a> {
    input: &'a str,
}

/// Lean's `default : Char`, returned by `String.Pos.Raw.get` at the end of the input.
const DEFAULT_CHAR: char = 'A';

impl<'a> P<'a> {
    fn at_end(&self, pos: usize) -> bool {
        pos >= self.input.len()
    }

    fn get(&self, pos: usize) -> char {
        self.input
            .get(pos..)
            .and_then(|s| s.chars().next())
            .unwrap_or(DEFAULT_CHAR)
    }

    fn next(&self, pos: usize) -> usize {
        pos + self.get(pos).len_utf8()
    }

    fn finish_comment_block(&self, mut s: State, mut nesting: usize) -> State {
        loop {
            let i = s.pos;
            if self.at_end(i) {
                s.error = Some("unterminated comment".into());
                return s;
            }
            let curr = self.get(i);
            let i = self.next(i);
            if curr == '-' {
                if self.at_end(i) {
                    s.error = Some("unterminated comment".into());
                    return s;
                }
                if self.get(i) == '/' {
                    s.pos = self.next(i);
                    if nesting == 1 {
                        return s;
                    }
                    nesting -= 1;
                } else {
                    s.pos = i;
                }
            } else if curr == '/' {
                if self.at_end(i) {
                    s.error = Some("unterminated comment".into());
                    return s;
                }
                if self.get(i) == '-' {
                    s.pos = self.next(i);
                    nesting += 1;
                } else {
                    s.pos = i;
                }
            } else {
                s.pos = i;
            }
        }
    }

    fn take_until(&self, mut s: State, p: impl Fn(char) -> bool) -> State {
        while !self.at_end(s.pos) && !p(self.get(s.pos)) {
            s.pos = self.next(s.pos);
        }
        s
    }

    fn whitespace(&self, mut s: State) -> State {
        loop {
            let i = s.pos;
            if self.at_end(i) {
                return s;
            }
            let curr = self.get(i);
            if curr == '\t' {
                s.error = Some(
                    "tabs are not allowed; please configure your editor to expand them".into(),
                );
                return s;
            } else if matches!(curr, ' ' | '\r' | '\n') {
                s.pos = self.next(i);
            } else if curr == '-' {
                let i = self.next(i);
                if self.get(i) == '-' {
                    s.pos = self.next(i);
                    s = self.take_until(s, |c| c == '\n');
                } else {
                    return s;
                }
            } else if curr == '/' {
                let i = self.next(i);
                if self.get(i) == '-' {
                    let i = self.next(i);
                    let curr = self.get(i);
                    if curr == '-' || curr == '!' {
                        return s; // `/--` and `/-!` doc comments are tokens
                    }
                    s.pos = self.next(i);
                    s = self.finish_comment_block(s, 1);
                    if s.error.is_some() {
                        return s;
                    }
                } else {
                    return s;
                }
            } else {
                return s;
            }
        }
    }

    /// `keywordCore k failure success`: no word-boundary check, exactly as in Lean.
    fn keyword_core(
        &self,
        s: State,
        k: &str,
        failure: impl FnOnce(State) -> State,
        success: impl FnOnce(State) -> State,
    ) -> State {
        let rest = &self.input[s.pos.min(self.input.len())..];
        if rest.starts_with(k) {
            let mut t = s;
            t.pos += k.len();
            success(self.whitespace(t))
        } else {
            failure(s)
        }
    }

    fn is_id_cont(&self, s: &State) -> bool {
        if self.get(s.pos) == '.' {
            let i = self.next(s.pos);
            if self.at_end(i) {
                return false;
            }
            let c = self.get(i);
            is_id_first(c) || c == ID_BEGIN_ESCAPE
        } else {
            false
        }
    }

    fn module_ident(&self, mut s: State) -> State {
        let mut module = Name::anonymous();
        loop {
            let i = s.pos;
            if self.at_end(i) {
                s.error = Some("unexpected end of input".into());
                return s;
            }
            let curr = self.get(i);
            if curr == ID_BEGIN_ESCAPE {
                let start = self.next(i);
                s.pos = start;
                s = self.take_until(s, |c| c == ID_END_ESCAPE);
                if self.at_end(s.pos) {
                    s.error = Some("unterminated identifier escape".into());
                    return s;
                }
                let stop = s.pos;
                s.pos = self.next(s.pos);
                module = module.str(&self.input[start..stop]);
            } else if is_id_first(curr) {
                let start = i;
                s.pos = self.next(i);
                s = self.take_until(s, |c| !is_id_rest_fast(c));
                module = module.str(&self.input[start..s.pos]);
            } else {
                s.error = Some("expected identifier".into());
                return s;
            }
            if self.is_id_cont(&s) {
                s.pos = self.next(s.pos);
            } else {
                // finalize
                s.imports.push(Import {
                    module,
                    is_meta: s.is_meta,
                    import_all: s.import_all,
                    is_exported: s.is_exported,
                });
                let mut s = self.whitespace(s);
                s.is_meta = false;
                s.import_all = false;
                s.is_exported = !s.is_module;
                return s;
            }
        }
    }

    fn set_flag(s: State, f: impl FnOnce(&mut State)) -> State {
        let mut s = s;
        if s.is_module {
            f(&mut s);
        } else {
            s.bad_modifier = true;
        }
        s
    }

    /// One `[public] [meta] import [all] M`.
    fn import_cmd(&self, s: State) -> State {
        // atomic (keywordCore "public" ... >> keywordCore "meta" ... >> keyword "import")
        let pos = s.pos;
        let mut t = self.keyword_core(
            s,
            "public",
            |s| s,
            |s| Self::set_flag(s, |s| s.is_exported = true),
        );
        if t.error.is_none() {
            t = self.keyword_core(
                t,
                "meta",
                |s| s,
                |s| Self::set_flag(s, |s| s.is_meta = true),
            );
        }
        if t.error.is_none() {
            t = self.keyword_core(
                t,
                "import",
                |mut s| {
                    s.error = Some("`import` expected".into());
                    s
                },
                |s| s,
            );
        }
        if t.error.is_some() {
            t.pos = pos;
            return t;
        }
        let t = self.keyword_core(
            t,
            "all",
            |s| s,
            |s| Self::set_flag(s, |s| s.import_all = true),
        );
        if t.error.is_some() {
            return t;
        }
        self.module_ident(t)
    }

    fn main(&self, s: State) -> State {
        let s = self.keyword_core(
            s,
            "module",
            |mut s| {
                s.is_module = false;
                s.is_exported = true;
                s
            },
            |mut s| {
                s.is_module = true;
                s.is_exported = false;
                s
            },
        );
        if s.error.is_some() {
            return s;
        }
        let s = self.keyword_core(
            s,
            "prelude",
            |mut s| {
                s.imports.push(Import::plain(Name::from_dotted("Init")));
                s.imports.push(Import {
                    is_meta: true,
                    ..Import::plain(Name::from_dotted("Init"))
                });
                s
            },
            |s| s,
        );
        if s.error.is_some() {
            return s;
        }
        // manyImports: every branch continues from the state after the attempt, as in Lean, so
        // the state is moved, never copied.
        let mut s = s;
        loop {
            let pos = s.pos;
            let mut t = self.import_cmd(s);
            if t.error.is_some() {
                if t.pos == pos {
                    t.error = None;
                    t.bad_modifier = false;
                }
                return t;
            } else if t.bad_modifier {
                t.pos = pos;
                t.bad_modifier = false;
                t.error = Some("cannot use 'public', 'meta', or 'all' without 'module'".into());
                return t;
            }
            s = t;
        }
    }
}

fn is_id_rest_fast(c: char) -> bool {
    c.is_ascii_alphanumeric()
        || (c != '.'
            && c != '\n'
            && c != ' '
            && (c == '_'
                || c == '\''
                || c == '!'
                || c == '?'
                || is_letter_like(c)
                || is_sub_script_alnum(c)))
}

/// A header parse error, with Lean's 1-based line and 0-based column.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeaderError {
    pub line: usize,
    pub column: usize,
    pub message: String,
}

/// `Lean.parseImports'`.
pub fn parse_header(input: &str) -> Result<Header, HeaderError> {
    let p = P { input };
    let init = State {
        imports: Vec::new(),
        pos: 0,
        bad_modifier: false,
        error: None,
        is_module: false,
        is_meta: false,
        is_exported: false,
        import_all: false,
    };
    let s = p.whitespace(init);
    let s = if s.error.is_some() { s } else { p.main(s) };
    match s.error {
        None => Ok(Header {
            imports: s.imports,
            is_module: s.is_module,
        }),
        Some(message) => {
            let pos = s.pos.min(input.len());
            let before = &input[..pos];
            let line = before.matches('\n').count() + 1;
            let column = before.rsplit('\n').next().unwrap_or("").chars().count();
            Err(HeaderError {
                line,
                column,
                message,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn imports(src: &str) -> Vec<(String, bool, bool, bool)> {
        parse_header(src)
            .unwrap()
            .imports
            .into_iter()
            .map(|i| (i.module.to_string(), i.is_exported, i.is_meta, i.import_all))
            .collect()
    }

    #[test]
    fn plain_file() {
        let h = parse_header("import Foo.Basic\n\ndef legacy := hello\n").unwrap();
        assert!(!h.is_module);
        assert_eq!(
            imports("import Foo.Basic\n\ndef legacy := hello\n"),
            vec![
                ("Init".into(), true, false, false),
                ("Init".into(), true, true, false),
                ("Foo.Basic".into(), true, false, false)
            ]
        );
    }

    #[test]
    fn module_file() {
        let src = "module\n\n-- comment\n/- block /- nested -/ -/\npublic import Foo.Basic\nmeta import Bar\nimport all «Baz».Qux\n\n/-! doc -/\nimport NotAnImport\n";
        let h = parse_header(src).unwrap();
        assert!(h.is_module);
        assert_eq!(
            imports(src),
            vec![
                ("Init".into(), true, false, false),
                ("Init".into(), true, true, false),
                ("Foo.Basic".into(), true, false, false),
                ("Bar".into(), false, true, false),
                ("Baz.Qux".into(), false, false, true),
            ]
        );
    }

    #[test]
    fn prelude_and_errors() {
        assert_eq!(
            imports("prelude\nimport Init.Core\n"),
            vec![("Init.Core".into(), true, false, false)]
        );
        let e = parse_header("public import Foo\n").unwrap_err();
        assert_eq!(
            e.message,
            "cannot use 'public', 'meta', or 'all' without 'module'"
        );
        let e = parse_header("import Foo\n\timport Bar").unwrap_err();
        assert_eq!((e.line, e.column), (2, 0));
        let e = parse_header("/- unterminated").unwrap_err();
        assert_eq!(e.message, "unterminated comment");
    }
}
