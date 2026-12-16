//! Version-adapter C-ABI entry-point trampolines for `slean-parser` (spec 036 FR4).

slean_version::if_lt_4_36! {
    use super::doc as d;
    use lean_obj::{LString, Nat, Obj, Value as _};
    use lean_types::init::prelude::{PosRaw, PosRawApi as _, Syntax};
    use lean_types::lean::data::position::FileMap;
    use lean_types::lean::doc_string::parser::{BlockCtxt, InlineCtxt};
    use lean_types::lean::exception::Exception;
    use lean_types::lean::parser::types::{ParserContext, ParserState};
    use lean_types::monad::FormatterM;
    use lean_types::{Option as LOption, OptionApi as _, Prod, ProdApi as _};

    /// `<= v4.35` `versoSyntaxToString' stx i st`: returns `((), st ++ formatted)`.
    pub fn verso_syntax_to_string_prime(stx: Syntax, _i: &Nat, st: LString) -> Obj {
        let mut s = st.as_str().to_owned();
        if let Some(txt) = crate::data::vocab::syntax::reprint(stx).get() {
            s.push_str(txt.as_str());
        }
        Prod::new(Obj::boxed(0), LString::new(&s)).into_obj()
    }

    /// `<= v4.35` `document.formatter`: identity formatter for Verso documents.
    pub fn document_formatter(_m: &mut FormatterM<'_>) -> Result<Obj, Exception> {
        Ok(Obj::boxed(0))
    }

    /// `<= v4.35` `nameArgWhitespace (minIndent? : Option Nat) c s`.
    pub fn name_arg_whitespace(
        _min_indent: LOption<Nat>,
        c: ParserContext,
        s: ParserState,
    ) -> ParserState {
        d::name_arg_whitespace(&c, s)
    }

    /// `<= v4.35` `BlockCtxt.forDocString text start end` (3 args; no `openPos`).
    pub fn block_ctxt_for_doc_string(text: FileMap, start: PosRaw, end: PosRaw) -> BlockCtxt {
        let s = start.byte_idx().to_small().unwrap_or(0);
        let e = end.byte_idx().to_small().unwrap_or(0);
        d::block_ctxt_for_doc_string(&text, s, s, e)
    }

    /// `<= v4.35` `Lean.Doc.Parser.arg`: `ParserFn`.
    pub fn arg(c: ParserContext, s: ParserState) -> ParserState {
        let skip = super::imports::doc_skip_fn_pap();
        d::arg_fn(&skip, &skip, &c, s)
    }

    /// `<= v4.35` `Lean.Doc.Parser.arg._lam_0`.
    pub fn arg_lam_0(tail: Obj, closes: Obj, c: Obj, s: Obj) -> Obj {
        let tail = lean_obj::closure::Closure::from_obj(tail);
        let closes = lean_obj::closure::Closure::from_obj(closes);
        d::arg_fn(&tail, &closes, &ParserContext::from_obj(c), ParserState::from_obj(s)).into_obj()
    }

    /// `<= v4.35` `Lean.Doc.Parser.inline`: `InlineCtxt -> ParserFn`.
    pub fn inline(ctxt: InlineCtxt, c: ParserContext, s: ParserState) -> ParserState {
        d::inline_fn(&ctxt, &c, s)
    }

    /// `<= v4.35` `Lean.Doc.Parser.block`: `BlockCtxt -> ParserFn`.
    pub fn block(ctxt: BlockCtxt, c: ParserContext, s: ParserState) -> ParserState {
        d::block_fn(&ctxt, &c, s)
    }

    /// `<= v4.35` `Lean.Doc.Parser.document`: `BlockCtxt -> ParserFn`.
    pub fn document(ctxt: BlockCtxt, c: ParserContext, s: ParserState) -> ParserState {
        d::document_fn(&ctxt, &c, s)
    }

    /// `<= v4.35` `Lean.addInheritedDocString` (5 args, no `MonadLiftT IO m`).
    pub fn add_inherited_doc_string(
        monad: lean_types::init::prelude::Monad<Obj>,
        err: lean_types::lean::exception::MonadError<Obj>,
        menv: lean_types::lean::environment::MonadEnv<Obj>,
        decl_name: lean_types::init::prelude::Name,
        target: lean_types::init::prelude::Name,
    ) -> Obj {
        lean_obj::import! {
            fn orig(
                monad: lean_types::init::prelude::Monad<Obj>,
                err: lean_types::lean::exception::MonadError<Obj>,
                menv: lean_types::lean::environment::MonadEnv<Obj>,
                decl_name: lean_types::init::prelude::Name,
                target: lean_types::init::prelude::Name,
            ) -> Obj = "slean_lean_l_Lean_addInheritedDocString___redArg";
        }
        orig(monad, err, menv, decl_name, target)
    }

    /// `<= v4.35` `Lean.addDocStringCore'` (takes `&MonadLiftT` in v4.35).
    pub fn add_doc_string_core_prime(
        monad: lean_types::init::prelude::Monad<Obj>,
        err: lean_types::lean::exception::MonadError<Obj>,
        menv: lean_types::lean::environment::MonadEnv<Obj>,
        lift: &lean_types::init::prelude::MonadLiftT<Obj, Obj>,
        decl_name: lean_types::init::prelude::Name,
        doc: LOption<LString>,
    ) -> Obj {
        super::doc_extension::writers::add_doc_string_core_prime(
            monad, err, menv, lift, decl_name, doc,
        )
    }
}
