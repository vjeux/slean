//! The closures compiled Lean builds over the parser's functions and lambdas (import!'s `pap` form,
//! spec 016 FR21): the same functions, arities and fixed arguments, so the safe port builds the
//! closures Lean's compiled code builds. Over a ported function the symbol is the port's export.

lean_obj::import! {
    pub pap fn adapt_cacheable_context_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_adaptCacheableContextFn" / 4;
    pub pap fn adapt_uncacheable_context_fn_lam_0_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_adaptUncacheableContextFn___lam__0" / 4;
    pub pap fn andthen_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_andthenFn" / 4;
    pub pap fn andthen_info_lam_0_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_andthenInfo___lam__0" / 3;
    pub pap fn andthen_info_lam_1_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_andthenInfo___lam__1" / 3;
    pub pap fn any_of_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_anyOfFn" / 3;
    pub pap fn atomic_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_atomicFn" / 3;
    pub pap fn category_parser_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_categoryParserFn" / 3;
    pub pap fn category_parser_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_categoryParser___lam__0" / 2;
    pub pap fn char_lit_fn_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_charLitFn" / 2;
    pub pap fn check_col_eq_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_checkColEqFn" / 3;
    pub pap fn check_col_ge_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_checkColGeFn" / 3;
    pub pap fn check_col_gt_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_checkColGtFn" / 3;
    pub pap fn check_lhs_prec_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_checkLhsPrecFn___boxed" / 3;
    pub pap fn check_linebreak_before_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_checkLinebreakBeforeFn___boxed" / 3;
    pub pap fn check_line_eq_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_checkLineEqFn" / 3;
    pub pap fn check_no_ws_before_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_checkNoWsBeforeFn___boxed" / 3;
    pub pap fn check_prec_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_checkPrecFn___boxed" / 3;
    pub pap fn check_stack_top_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_checkStackTopFn___boxed" / 4;
    pub pap fn check_ws_before_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_checkWsBeforeFn___boxed" / 3;
    pub pap fn ch_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_chFn___boxed" / 4;
    pub pap fn ch_fn_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_chFn___lam__0___boxed" / 2;
    pub pap fn dbg_trace_state_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_dbgTraceStateFn" / 4;
    pub pap fn dbg_trace_state_fn_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_dbgTraceStateFn___lam__0___boxed" / 2;
    pub pap fn eoi_fn_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_eoiFn___boxed" / 2;
    pub pap fn error_at_saved_pos_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_errorAtSavedPosFn___boxed" / 4;
    pub pap fn error_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_errorFn___boxed" / 3;
    pub pap fn field_idx_fn_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_fieldIdxFn" / 2;
    pub pap fn finish_comment_block_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_finishCommentBlock___boxed" / 4;
    pub pap fn hex_digit_fn_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_hexDigitFn___boxed" / 2;
    pub pap fn hexnum_fn_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_hexnumFn" / 2;
    pub pap fn hygiene_info_fn_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_hygieneInfoFn___boxed" / 2;
    pub pap fn ident_eq_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_identEqFn" / 3;
    pub pap fn ident_fn_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_identFn" / 2;
    pub pap fn leading_parser_aux_pap(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_leadingParserAux___boxed" / 5;
    pub pap fn lookahead_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_lookaheadFn" / 3;
    pub pap fn many1_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_many1Fn" / 3;
    pub pap fn many_aux_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_manyAux" / 3;
    pub pap fn many_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_manyFn" / 3;
    pub pap fn name_lit_fn_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_nameLitFn" / 2;
    pub pap fn node_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_nodeFn" / 4;
    pub pap fn node_info_lam_0_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_nodeInfo___lam__0" / 3;
    pub pap fn non_reserved_symbol_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_nonReservedSymbolFn" / 3;
    pub pap fn not_followed_by_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_notFollowedByFn___boxed" / 4;
    pub pap fn num_lit_fn_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_numLitFn" / 2;
    pub pap fn optional_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_optionalFn" / 3;
    pub pap fn orelse_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_orelseFn" / 4;
    pub pap fn quoted_string_fn_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_quotedStringFn" / 2;
    pub pap fn recover_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_recoverFn" / 4;
    pub pap fn recover_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_recover___lam__0___boxed" / 2;
    pub pap fn recover_prime_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_recover_x27___lam__0" / 4;
    pub pap fn satisfy_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_satisfyFn___boxed" / 4;
    pub pap fn scientific_lit_fn_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_scientificLitFn" / 2;
    pub pap fn sep_by1_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_sepBy1Fn___boxed" / 5;
    pub pap fn sep_by_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_sepByFn___boxed" / 5;
    pub pap fn set_expected_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_setExpectedFn" / 4;
    pub pap fn set_lhs_prec_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_setLhsPrecFn___boxed" / 3;
    pub pap fn str_lit_fn_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_strLitFn" / 2;
    pub pap fn str_lit_fn_aux_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_strLitFnAux___boxed" / 4;
    pub pap fn symbol_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_symbolFn" / 3;
    pub pap fn symbol_fn_aux_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_symbolFnAux___lam__0___boxed" / 2;
    pub pap fn symbol_info_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_symbolInfo___lam__0" / 2;
    pub pap fn take_while_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_takeWhileFn___boxed" / 3;
    pub pap fn take_while_fn_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_takeWhileFn___lam__0___boxed" / 2;
    pub pap fn token_with_antiquot_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_tokenWithAntiquot___lam__0" / 3;
    pub pap fn trailing_node_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_trailingNodeFn" / 4;
    pub pap fn unicode_symbol_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_unicodeSymbolFn" / 4;
    pub pap fn unicode_symbol_fn_aux_lam_0_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_unicodeSymbolFnAux___lam__0___boxed" / 3;
    pub pap fn unicode_symbol_info_lam_0_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_unicodeSymbolInfo___lam__0" / 3;
    pub pap fn whitespace_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_whitespace" / 2;
    pub pap fn with_antiquot_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withAntiquotFn___boxed" / 5;
    pub pap fn with_antiquot_suffix_splice_lam_0_pap(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withAntiquotSuffixSplice___lam__0" / 5;
    pub pap fn with_cache_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withCacheFn" / 4;
    pub pap fn with_forbidden_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withForbidden___lam__0" / 2;
    pub pap fn with_position_after_linebreak_lam_0_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withPositionAfterLinebreak___lam__0___boxed" / 3;
    pub pap fn with_position_after_linebreak_lam_1_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withPositionAfterLinebreak___lam__1" / 3;
    pub pap fn with_position_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withPosition___lam__0___boxed" / 2;
    pub pap fn with_position_lam_1_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withPosition___lam__1" / 3;
    pub pap fn with_reset_cache_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withResetCacheFn" / 3;
    pub pap fn with_reset_cache_fn_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withResetCacheFn___lam__0" / 3;
    pub pap fn with_result_of_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_withResultOfFn" / 4;
    pub pap fn add_quot_depth_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l___private_Lean_Parser_Basic_0__Lean_Parser_addQuotDepth___lam__0___boxed" / 2;
    // Lean.Parser.StrInterpolation.
    pub pap fn interpolated_str_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_interpolatedStrFn" / 3;
    // Closures compiled Lean keeps as closed terms (static closures).
    pub pap fn many1_unbox_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_many1Unbox___lam__0___boxed" / 1;
    pub pap fn whitespace_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_whitespace___lam__0___boxed" / 1;
    pub pap fn is_quotable_char_default_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_isQuotableCharDefault___boxed" / 1;
    pub pap fn bin_number_fn_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_binNumberFn___lam__0___boxed" / 1;
    pub pap fn octal_number_fn_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_octalNumberFn___lam__0___boxed" / 1;
    pub pap fn hex_number_fn_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_hexNumberFn___lam__0___boxed" / 1;
    pub pap fn take_until_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_takeUntilFn___boxed" / 3;
    pub pap fn raw_ident_fn_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_rawIdentFn___boxed" / 3;
    pub pap fn without_position_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_withoutPosition___lam__0" / 1;
    pub pap fn without_forbidden_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_withoutForbidden___lam__0" / 1;
    pub pap fn suppress_inside_quot_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_suppressInsideQuot___lam__0" / 1;
    pub pap fn check_no_immediate_colon_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_checkNoImmediateColon___lam__0___boxed" / 2;
    pub pap fn push_none_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_pushNone___lam__0___boxed" / 2;
    pub pap fn skip_lam_0_pap() -> lean_obj::closure::Closure = "l_Lean_Parser_skip___lam__0___boxed" / 2;
}

slean_version::if_ge_4_34! {
    lean_obj::import! {
        pub pap fn with_forbiddens_red_arg_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_Parser_withForbiddens___redArg___lam__0" / 2;
    }
}
slean_version::if_lt_4_34! {
    /// spec 036 FR4: `withForbiddens` was introduced in v4.34. v4.33's context has one
    /// `forbiddenTk?`, which `withForbiddens tks` sets to `tks[0]?`: `withForbidden tks[0]`'s
    /// closure (`withoutForbidden`'s without a token), closures of compiled code, so that an
    /// environment holding the parsers can be compacted (`--incr-header-save`).
    pub fn with_forbiddens_red_arg_lam_0_pap(a0: lean_obj::Obj) -> lean_obj::closure::Closure {
        use lean_obj::Value as _;
        match lean_obj::LArray::<lean_obj::LString>::from_obj(a0).get(0).cloned() {
            Some(tk) => with_forbidden_lam_0_pap(tk.into_obj()),
            None => without_forbidden_lam_0_pap(),
        }
    }
}

lean_obj::import! {
    /// `skipFn` (`Lean.Doc.Parser`) as compiled Lean passes it: the closure of its boxed form.
    pub pap fn doc_skip_fn_pap() -> lean_obj::closure::Closure = "l_Lean_Doc_Parser_skipFn___boxed" / 2;
}

lean_obj::import! {
    /// `ifVersoFn ifVerso ifNotVerso` as compiled `ifVerso` builds it.
    pub pap fn if_verso_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_Parser_ifVersoFn" / 4;
    /// `ifVersoModuleDocsFn ifVerso ifNotVerso` as compiled `ifVersoModuleDocs` builds it.
    pub pap fn if_verso_module_docs_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Doc_Parser_ifVersoModuleDocsFn" / 4;
    /// `withoutVersoSyntax`'s context adaptation (a static closure).
    pub pap fn without_verso_lam_pap() -> lean_obj::closure::Closure = "l_Lean_Doc_Parser_withoutVersoSyntax___lam__0" / 1;
    /// `adaptUncacheableContextFn f p` as compiled code builds it.
    pub pap fn adapt_uncacheable_context_fn_pap(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::closure::Closure = "l_Lean_Parser_adaptUncacheableContextFn" / 4;
}
