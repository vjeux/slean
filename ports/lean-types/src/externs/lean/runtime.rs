lean_obj::import! {
    /// `Lean.openSSLVersionFn`
    #[slot]
    pub fn open_ssl_version_fn(a0: lean_obj::Obj) -> lean_obj::Nat = "lean_openssl_version";
    /// `Lean.openSSLLinkedVersionFn`
    #[slot]
    pub fn open_ssl_linked_version_fn(a0: lean_obj::Obj) -> lean_obj::Nat = "lean_openssl_linked_version";
    /// `Lean.libUVVersionFn`
    #[slot]
    pub fn lib_uv_version_fn(a0: lean_obj::Obj) -> lean_obj::Nat = "lean_libuv_version";
    /// `Lean.closureMaxArgsFn`
    #[slot]
    pub fn closure_max_args_fn(a0: lean_obj::Obj) -> lean_obj::Nat = "lean_closure_max_args";
    /// `Lean.maxSmallNatFn`
    #[slot]
    pub fn max_small_nat_fn(a0: lean_obj::Obj) -> lean_obj::Nat = "lean_max_small_nat";
}
