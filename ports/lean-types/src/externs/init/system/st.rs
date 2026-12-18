lean_obj::import! {
    /// `ST.Prim.Ref.swap`
    pub fn r_ref_swap<T0: lean_obj::Value, T1: lean_obj::Value>(r2: &lean_types::init::system::st::Ref<T0, T1>, a3: T1) -> T1 = "lean_st_ref_swap";
    /// `ST.Prim.Ref.take`
    pub fn r_ref_take<T0: lean_obj::Value, T1: lean_obj::Value>(r2: &lean_types::init::system::st::Ref<T0, T1>) -> T1 = "lean_st_ref_take";
    /// `ST.Prim.Ref.put`
    pub fn r_ref_put_<T0: lean_obj::Value, T1: lean_obj::Value>(r2: &lean_types::init::system::st::Ref<T0, T1>, a3: T1) -> lean_obj::Obj = "lean_st_ref_put";
    /// `ST.Prim.Ref.set` (an `@[extern]` primitive up to v4.34)
    pub fn r_ref_set<T0: lean_obj::Value, T1: lean_obj::Value>(r2: &lean_types::init::system::st::Ref<T0, T1>, a3: T1) -> lean_obj::Obj = "lean_st_ref_set";
    /// `ST.Prim.Ref.get`
    pub fn r_ref_get_<T0: lean_obj::Value, T1: lean_obj::Value>(r2: &lean_types::init::system::st::Ref<T0, T1>) -> T1 = "lean_st_ref_get";
    /// `ST.Prim.mkRef`
    pub fn prim_mk_ref<T0: lean_obj::Value, T1: lean_obj::Value>(a2: T1) -> lean_types::init::system::st::Ref<T0, T1> = "lean_st_mk_ref";
}
