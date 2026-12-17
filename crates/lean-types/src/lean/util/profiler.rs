//! Lean module `Lean.Util.Profiler`: its structures and inductive types as Rust items (spec 016 FR68):
//! `#[lean_struct]`/`#[lean_enum]` lay out each constructor from its fields' types, and
//! `#[derive(Lean..)]` writes Lean's derived instances (spec 016 FR69).

#[lean_obj::lean_struct("Lean.Firefox.Category")]
#[derive(LeanToJson, LeanFromJson)]
pub struct Category {
    name: crate::init::prelude::Name,
    color: lean_obj::LString,
    subcategories: lean_obj::LArray<lean_obj::LString>,
}

#[lean_obj::lean_struct("Lean.Firefox.FrameTable")]
#[derive(LeanToJson, LeanFromJson, LeanInhabited)]
#[lean(default = <FrameTable as FrameTableApi>::mk(<lean_obj::LArray<lean_obj::Int>>::new(), <lean_obj::LArray<lean_obj::Nat>>::new(), <lean_obj::LArray<crate::Option<lean_obj::Nat>>>::new(), <lean_obj::LArray<crate::Option<lean_obj::Nat>>>::new(), <lean_obj::LArray<lean_obj::Nat>>::new(), <lean_obj::LArray<crate::Option<crate::lean::data::json::basic::Json>>>::new(), <lean_obj::LArray<crate::Option<crate::lean::data::json::basic::Json>>>::new(), <lean_obj::LArray<crate::Option<crate::lean::data::json::basic::Json>>>::new(), <lean_obj::LArray<crate::Option<lean_obj::Nat>>>::new(), <lean_obj::LArray<crate::Option<lean_obj::Nat>>>::new(), lean_obj::Nat::from_u64(0)))]
pub struct FrameTable {
    address: lean_obj::LArray<lean_obj::Int>,
    inline_depth: lean_obj::LArray<lean_obj::Nat>,
    category: lean_obj::LArray<crate::Option<lean_obj::Nat>>,
    subcategory: lean_obj::LArray<crate::Option<lean_obj::Nat>>,
    func: lean_obj::LArray<lean_obj::Nat>,
    native_symbol: lean_obj::LArray<crate::Option<crate::lean::data::json::basic::Json>>,
    #[lean("innerWindowID")]
    inner_window_id: lean_obj::LArray<crate::Option<crate::lean::data::json::basic::Json>>,
    implementation: lean_obj::LArray<crate::Option<crate::lean::data::json::basic::Json>>,
    line: lean_obj::LArray<crate::Option<lean_obj::Nat>>,
    column: lean_obj::LArray<crate::Option<lean_obj::Nat>>,
    length: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Firefox.FrameTable.Entry")]
pub struct Entry {
    address: lean_obj::Int,
    inline_depth: lean_obj::Nat,
    category: crate::Option<lean_obj::Nat>,
    subcategory: crate::Option<lean_obj::Nat>,
    func: lean_obj::Nat,
    native_symbol: crate::Option<crate::lean::data::json::basic::Json>,
    #[lean("innerWindowID")]
    inner_window_id: crate::Option<crate::lean::data::json::basic::Json>,
    implementation: crate::Option<crate::lean::data::json::basic::Json>,
    line: crate::Option<lean_obj::Nat>,
    column: crate::Option<lean_obj::Nat>,
}

#[lean_obj::lean_struct("Lean.Firefox.FuncTable")]
#[derive(LeanToJson, LeanFromJson)]
pub struct FuncTable {
    name: lean_obj::LArray<lean_obj::Nat>,
    #[lean("isJS")]
    is_js: lean_obj::LArray<crate::lean::data::json::basic::Json>,
    #[lean("relevantForJS")]
    relevant_for_js: lean_obj::LArray<crate::lean::data::json::basic::Json>,
    resource: lean_obj::LArray<lean_obj::Int>,
    file_name: lean_obj::LArray<crate::Option<lean_obj::Nat>>,
    line_number: lean_obj::LArray<crate::Option<lean_obj::Nat>>,
    column_number: lean_obj::LArray<crate::Option<lean_obj::Nat>>,
    length: lean_obj::Nat,
}

/// `Lean.Firefox.Milliseconds`, represented by its field `ms`.
pub type Milliseconds = f64;

#[lean_obj::lean_struct("Lean.Firefox.Profile")]
#[derive(LeanToJson, LeanFromJson)]
pub struct Profile {
    meta: ProfileMeta,
    libs: lean_obj::LArray<crate::lean::data::json::basic::Json>,
    threads: lean_obj::LArray<Thread>,
}

#[lean_obj::lean_struct("Lean.Firefox.ProfileMeta")]
#[derive(LeanToJson, LeanFromJson)]
pub struct ProfileMeta {
    interval: f64,
    start_time: f64,
    categories: lean_obj::LArray<Category>,
    process_type: lean_obj::Nat,
    product: lean_obj::LString,
    preprocessed_profile_version: lean_obj::Nat,
    marker_schema: lean_obj::LArray<crate::lean::data::json::basic::Json>,
    sample_units: SampleUnits,
}

#[lean_obj::lean_struct("Lean.Firefox.RawMarkerTable")]
#[derive(LeanToJson, LeanFromJson)]
pub struct RawMarkerTable {
    data: lean_obj::LArray<crate::lean::data::json::basic::Json>,
    name: lean_obj::LArray<crate::lean::data::json::basic::Json>,
    length: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Firefox.ResourceTable")]
#[derive(LeanToJson, LeanFromJson)]
pub struct ResourceTable {
    r#type: lean_obj::LArray<crate::lean::data::json::basic::Json>,
    length: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Firefox.SampleUnits")]
#[derive(LeanToJson, LeanFromJson)]
#[lean(borrowed(ToJson))]
pub struct SampleUnits {
    time: lean_obj::LString,
    event_delay: lean_obj::LString,
    #[lean("threadCPUDelta")]
    thread_cpu_delta: lean_obj::LString,
}

#[lean_obj::lean_struct("Lean.Firefox.SamplesTable")]
#[derive(LeanToJson, LeanFromJson)]
pub struct SamplesTable {
    stack: lean_obj::LArray<lean_obj::Nat>,
    time: lean_obj::LArray<crate::Boxed<f64>>,
    weight: lean_obj::LArray<crate::Boxed<f64>>,
    weight_type: lean_obj::LString,
    #[lean("threadCPUDelta")]
    thread_cpu_delta: lean_obj::LArray<crate::Boxed<f64>>,
    length: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Firefox.StackTable")]
#[derive(LeanToJson, LeanFromJson)]
pub struct StackTable {
    frame: lean_obj::LArray<lean_obj::Nat>,
    category: lean_obj::LArray<lean_obj::Nat>,
    subcategory: lean_obj::LArray<lean_obj::Nat>,
    prefix: lean_obj::LArray<crate::Option<lean_obj::Nat>>,
    length: lean_obj::Nat,
}

#[lean_obj::lean_struct("Lean.Firefox.Thread")]
#[derive(LeanToJson, LeanFromJson)]
pub struct Thread {
    name: lean_obj::LString,
    process_type: lean_obj::LString,
    is_main_thread: bool,
    samples: SamplesTable,
    markers: RawMarkerTable,
    stack_table: StackTable,
    frame_table: FrameTable,
    resource_table: ResourceTable,
    native_symbols: ResourceTable,
    string_array: lean_obj::LArray<lean_obj::LString>,
    func_table: FuncTable,
}

/// The kind markers of this module's types (`lean_obj::Kind`).
pub mod kinds {
    pub struct Category;
    pub struct FrameTable;
    pub struct Entry;
    pub struct FuncTable;
    pub struct Profile;
    pub struct ProfileMeta;
    pub struct RawMarkerTable;
    pub struct ResourceTable;
    pub struct SampleUnits;
    pub struct SamplesTable;
    pub struct StackTable;
    pub struct Thread;
}
