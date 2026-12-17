lean_obj::import! {
    /// `Lean.Meta.Match.getEquationsForImpl`
    #[slot]
    pub fn get_equations_for_impl(m: &mut lean_types::monad::MetaM<'_>, match_decl_name0: lean_types::init::prelude::Name) -> core::result::Result<lean_types::lean::meta::r#match::match_eqs_ext::MatchEqns, lean_types::lean::exception::Exception> = "lean_get_match_equations_for"(match_decl_name0, m..4 owned(0, 1, 2, 3));
}
