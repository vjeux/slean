//! Lean/Util/Profiler.lean: the Firefox profile of the trace profiler (`Profile.export`,
//! `Profile.collide`, `Thread.new`, `FrameTable.push`). The interning maps of `ThreadWithMaps`
//! live in Rust while a thread is built; the tables become Lean objects at the end.
//! Times are `Float` seconds coerced to `Milliseconds` (×1000) or `Microseconds` (×10⁶) where
//! Lean's coercions apply; literals (`0.0`, `1.0`) are not scaled.

use lean_obj::{Int, LArray, LString, Nat, Obj, Value};
use lean_types::lean::data::json::basic::Json;
use lean_types::lean::data::options::Options;
use lean_types::lean::message::{
    MessageData, MessageDataApi, MessageDataContext, MessageDataView, TraceDataApi,
};
use lean_types::lean::util::profiler::{
    Category, CategoryApi, FrameTable, FrameTableApi, FuncTable, FuncTableApi, Profile, ProfileApi,
    ProfileMeta, ProfileMetaApi, RawMarkerTable, RawMarkerTableApi, ResourceTable,
    ResourceTableApi, SampleUnits, SampleUnitsApi, SamplesTable, SamplesTableApi, StackTable,
    StackTableApi, Thread, ThreadApi,
};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi};
use slean_base::names::NameLit;
use std::collections::HashMap;

type LOption<T> = lean_types::Option<T>;

const CATEGORIES: [(NameLit, &str); 6] = [
    (name!("Other"), "gray"),
    (name!("Elab.async"), "gray"),
    (name!("Elab.block"), "brown"),
    (name!("Elab"), "red"),
    (name!("Meta"), "yellow"),
    (name!("Kernel"), "green"),
];
/// `categories`.
fn categories() -> LArray<Category> {
    LArray::from_vec(
        CATEGORIES
            .iter()
            .map(|(n, c)| Category::mk(crate::data::names::of(*n), LString::new(c), LArray::new()))
            .collect(),
    )
}
fn ms(x: f64) -> f64 {
    x * 1000.0
}
fn us(x: f64) -> f64 {
    x * 1000000.0
}

/// `getFirstStart? msg`: the first start time in the trace tree.
fn get_first_start(m: &MessageData) -> Option<f64> {
    match m.view() {
        MessageDataView::Trace { data, children, .. } => {
            if data.start_time() != 0.0 {
                return Some(data.start_time());
            }
            children.iter().find_map(get_first_start)
        }
        MessageDataView::WithContext { a1, .. } => get_first_start(a1),
        _ => None,
    }
}

/// `ThreadWithMaps`, with the tables as columns.
#[derive(Default)]
struct Builder {
    name: String,
    is_main: bool,
    s_stack: Vec<u64>,
    s_time: Vec<f64>,
    s_weight: Vec<f64>,
    s_cpu: Vec<f64>,
    st_frame: Vec<u64>,
    st_prefix: Vec<Option<u64>>,
    st_category: Vec<Nat>,
    st_subcategory: Vec<Nat>,
    ft_func: Vec<u64>,
    ft_category: Vec<Option<u64>>,
    ft_subcategory: Vec<Option<u64>>,
    strings: Vec<String>,
    string_map: HashMap<String, u64>,
    fn_name: Vec<u64>,
    func_map: HashMap<u64, u64>,
    stack_map: HashMap<(u64, Option<u64>), u64>,
    sample_map: HashMap<u64, u64>,
    last_time: f64,
}

impl Builder {
    fn new(name: String) -> Builder {
        Builder {
            name,
            is_main: true,
            ..Default::default()
        }
    }
    fn push_samples(&mut self, stack: u64, t1: f64, t2: f64, w2: f64, c2: f64) {
        self.s_stack.push(stack);
        self.s_stack.push(stack);
        self.s_time.push(t1);
        self.s_time.push(t2);
        self.s_weight.push(0.0);
        self.s_weight.push(w2);
        self.s_cpu.push(0.0);
        self.s_cpu.push(c2);
    }
    fn str_idx(&mut self, s: String) -> u64 {
        if let Some(&i) = self.string_map.get(&s) {
            return i;
        }
        let i = self.string_map.len() as u64;
        self.strings.push(s.clone());
        self.string_map.insert(s, i);
        i
    }
    fn func_idx(&mut self, str_idx: u64, category: Option<u64>) -> u64 {
        if let Some(&i) = self.func_map.get(&str_idx) {
            return i;
        }
        let i = self.func_map.len() as u64;
        self.fn_name.push(str_idx);
        self.ft_func.push(i);
        self.ft_category.push(category);
        self.ft_subcategory.push(None);
        self.func_map.insert(str_idx, i);
        i
    }
    /// The stack's index; a new one is added with the category and subcategory `kind` gives.
    fn stack_idx(
        &mut self,
        frame: u64,
        parent: Option<u64>,
        kind: impl FnOnce() -> (Nat, Nat),
    ) -> u64 {
        if let Some(&i) = self.stack_map.get(&(frame, parent)) {
            return i;
        }
        let i = self.stack_map.len() as u64;
        self.st_frame.push(frame);
        self.st_prefix.push(parent);
        let (category, subcategory) = kind();
        self.st_category.push(category);
        self.st_subcategory.push(subcategory);
        self.stack_map.insert((frame, parent), i);
        i
    }
    /// `addTrace pp thread trace`: the trace's samples, stacks and frames added to the thread
    /// (`(·.2) <$> StateT.run (go none none trace) thread`).
    fn add_trace(&mut self, pp: bool, trace: &MessageData) {
        self.go(pp, None, None, trace);
    }
    /// `addTrace.go parentStackIdx? ctx? msg`.
    fn go(
        &mut self,
        pp: bool,
        parent: Option<u64>,
        ctx: Option<&MessageDataContext>,
        m: &MessageData,
    ) {
        match m.view() {
            MessageDataView::Trace {
                data,
                msg,
                children,
            } => {
                if data.start_time() == 0.0 {
                    return;
                }
                let mut func_name =
                    slean_init::core_data::init::data::to_string::name::name_to_string(
                        data.cls().clone(),
                        true,
                    )
                    .as_str()
                    .to_owned();
                if !data.tag().as_str().is_empty() {
                    func_name = format!("{func_name}: {}", data.tag().as_str());
                }
                if pp {
                    let ctx_o = match ctx {
                        Some(c) => LOption::some(c.clone()),
                        None => LOption::none(),
                    };
                    let f = crate::data::vocab::message_format::message_format(msg.clone(), ctx_o);
                    let s = slean_init::core_data::init::data::format::basic::pretty(
                        f,
                        &Nat::small(120),
                        Nat::small(0),
                        Nat::small(0),
                    );
                    func_name = format!("{func_name}: {}", s.as_str());
                }
                let str_idx = self.str_idx(func_name);
                let category = CATEGORIES
                    .iter()
                    .position(|(n, _)| {
                        crate::data::data::name::is_prefix_of(
                            &crate::data::names::of(*n),
                            data.cls(),
                        )
                    })
                    .unwrap_or(0) as u64;
                let frame_idx = self.func_idx(str_idx, Some(category));
                let stack_idx = self.stack_idx(frame_idx, parent, || {
                    (Nat::from_u64(category), Nat::small(0))
                });
                self.last_time = data.start_time();
                for c in children.iter() {
                    if let Some(next) = get_first_start(c) {
                        let last = self.last_time;
                        self.push_samples(
                            stack_idx,
                            ms(last),
                            ms(next),
                            ms(next - last),
                            us(next - last),
                        );
                        self.go(pp, Some(stack_idx), ctx, c);
                    }
                }
                let last = self.last_time;
                let stop = data.stop_time();
                self.last_time = stop;
                self.push_samples(
                    stack_idx,
                    ms(last),
                    ms(stop),
                    ms(stop - last),
                    us(stop - last),
                );
            }
            MessageDataView::WithContext { a0, a1 } => self.go(pp, parent, Some(a0), a1),
            _ => {}
        }
    }
    fn to_thread(self) -> Thread {
        fn nats(v: &[u64]) -> LArray<Nat> {
            LArray::from_vec(v.iter().map(|&x| Nat::from_u64(x)).collect())
        }
        fn opt_nats(v: &[Option<u64>]) -> LArray<LOption<Nat>> {
            LArray::from_vec(
                v.iter()
                    .map(|x| match x {
                        Some(n) => LOption::some(Nat::from_u64(*n)),
                        None => LOption::none(),
                    })
                    .collect(),
            )
        }
        fn floats(v: &[f64]) -> LArray<Boxed<f64>> {
            LArray::from_vec(v.iter().map(|&x| Boxed::new(x)).collect())
        }
        fn nones<T: Value>(n: usize) -> LArray<LOption<T>> {
            LArray::from_vec((0..n).map(|_| LOption::none()).collect())
        }
        let ns = self.s_stack.len() as u64;
        let samples = SamplesTable::mk(
            nats(&self.s_stack),
            floats(&self.s_time),
            floats(&self.s_weight),
            LString::new("tracing-ms"),
            floats(&self.s_cpu),
            Nat::from_u64(ns),
        );
        let stack_table = StackTable::mk(
            nats(&self.st_frame),
            LArray::from_vec(self.st_category),
            LArray::from_vec(self.st_subcategory),
            opt_nats(&self.st_prefix),
            Nat::from_u64(self.st_frame.len() as u64),
        );
        let nf = self.ft_func.len();
        let frame_table = FrameTable::mk(
            LArray::from_vec((0..nf).map(|_| Int::from_i64(-1)).collect()),
            LArray::from_vec((0..nf).map(|_| Nat::small(0)).collect()),
            opt_nats(&self.ft_category),
            opt_nats(&self.ft_subcategory),
            nats(&self.ft_func),
            nones::<Json>(nf),
            nones::<Json>(nf),
            nones::<Json>(nf),
            nones::<Nat>(nf),
            nones::<Nat>(nf),
            Nat::from_u64(nf as u64),
        );
        let nfn = self.fn_name.len();
        let func_table = FuncTable::mk(
            nats(&self.fn_name),
            LArray::new(),
            LArray::new(),
            LArray::from_vec((0..nfn).map(|_| Int::from_i64(-1)).collect()),
            nones::<Nat>(nfn),
            nones::<Nat>(nfn),
            nones::<Nat>(nfn),
            Nat::from_u64(nfn as u64),
        );
        Thread::mk(
            LString::new(&self.name),
            LString::new("default"),
            self.is_main,
            samples,
            RawMarkerTable::mk(LArray::new(), LArray::new(), Nat::small(0)),
            stack_table,
            frame_table,
            ResourceTable::mk(LArray::new(), Nat::small(0)),
            ResourceTable::mk(LArray::new(), Nat::small(0)),
            LArray::from_vec(self.strings.iter().map(|s| LString::new(s)).collect()),
            func_table,
        )
    }
}

/// `Thread.new name`: empty tables.
#[lean_obj::lean_export("Lean.Firefox.Thread.new")]
pub fn thread_new(name: LString) -> Thread {
    Builder::new(name.as_str().to_owned()).to_thread()
}
/// `FrameTable.push t e`: each field's column extended.
#[lean_obj::lean_export("Lean.Firefox.FrameTable.push")]
pub fn frame_table_push(t: FrameTable, e: lean_types::lean::util::profiler::Entry) -> FrameTable {
    use lean_types::lean::util::profiler::EntryApi;
    // Each column taken out of `t` and pushed in place, as Lean's `{ t with … }` on an
    // exclusive table.
    let length = t.length().add(&Nat::small(1));
    t.update_address(|c| c.push(e.address().clone()))
        .update_inline_depth(|c| c.push(e.inline_depth().clone()))
        .update_category(|c| c.push(e.category().clone()))
        .update_subcategory(|c| c.push(e.subcategory().clone()))
        .update_func(|c| c.push(e.func().clone()))
        .update_native_symbol(|c| c.push(e.native_symbol().clone()))
        .update_inner_window_id(|c| c.push(e.inner_window_id().clone()))
        .update_implementation(|c| c.push(e.implementation().clone()))
        .update_line(|c| c.push(e.line().clone()))
        .update_column(|c| c.push(e.column().clone()))
        .with_length(length)
}

/// `Profile.export name startTime traceStates opts`: one thread per thread id (the main thread
/// under `runFrontend`), the traces ordered by their first start time.
#[lean_obj::lean_export("Lean.Firefox.Profile.export", io, boxed)]
pub fn profile_export(
    name: LString,
    start_time: f64,
    trace_states: &LArray<lean_types::lean::util::trace::TraceState>,
    opts: &Options,
) -> Result<Profile, lean_types::init::system::io_error::Error> {
    use lean_types::lean::util::trace::{TraceElemApi, TraceStateApi};
    let mut tids: std::collections::BTreeMap<u64, Vec<lean_types::lean::util::trace::TraceState>> =
        Default::default();
    for ts in trace_states.iter() {
        tids.entry(ts.tid()).or_default().push(ts.clone());
    }
    let stop_time = lean_types::externs::init::system::io::mono_nanos_now()
        .to_u64()
        .map_or(0.0, |n| n as f64)
        / 1000000000.0;
    let pp = crate::data::data::options::get(
        opts,
        crate::lean_globals::lean::util::trace::TRACE_PROFILER_OUTPUT_PP.get(),
    );
    let mut threads = Vec::new();
    for (tid, states) in tids {
        let mut b = Builder::new(if tid == 0 {
            name.as_str().to_owned()
        } else {
            tid.to_string()
        });
        b.is_main = tid == 0;
        let mut traces: Vec<Vec<MessageData>> = states
            .iter()
            .map(|s| {
                crate::data::data::persistent_array::to_array(
                    lean_types::lean::data::persistent_array::PersistentArray::<Obj>::cast_ref(
                        s.traces().as_obj(),
                    ),
                )
                .iter()
                .map(|e| {
                    lean_types::lean::util::trace::TraceElem::cast_ref(e)
                        .msg()
                        .clone()
                })
                .collect()
            })
            .collect();
        let key = |tr: &Vec<MessageData>| tr.first().and_then(get_first_start).unwrap_or(0.0);
        slean_base::sort::qsort(&mut traces, |a, b| key(a) < key(b));
        let mut msgs: Vec<MessageData> = traces.into_iter().flatten().collect();
        if tid == 0 {
            let data = lean_types::lean::message::TraceData::mk(
                lean_name!("runFrontend"),
                LOption::none(),
                start_time,
                stop_time,
                true,
                LString::new(""),
            );
            let header = crate::data::vocab::message::message_of_format(
                lean_types::init::data::format::basic::Format::text(LString::new("")),
            );
            msgs = vec![MessageData::trace(data, header, LArray::from_vec(msgs))];
        }
        for m in &msgs {
            if b.last_time > 0.0 {
                if let Some(next) = get_first_start(m) {
                    let last = b.last_time;
                    b.s_stack.extend([0, 0]);
                    b.s_time.extend([ms(last), ms(next)]);
                    b.s_weight.extend([0.0, 0.0]);
                    b.s_cpu.extend([0.0, 0.0]);
                }
            }
            b.add_trace(pp, m);
        }
        threads.push(b.to_thread());
    }
    let meta = ProfileMeta::mk(
        0.0,
        ms(start_time),
        categories(),
        Nat::small(0),
        LString::new("lean"),
        Nat::small(48),
        LArray::new(),
        SampleUnits::mk(LString::new("ms"), LString::new("ms"), LString::new("µs")),
    );
    Ok(Profile::mk(meta, LArray::new(), LArray::from_vec(threads)))
}

/// `a[i]!`, `default` past the end.
fn at<T: Value>(a: &LArray<T>, i: &Nat, default: impl FnOnce() -> T) -> T {
    lean_obj::import! {
        fn lean_array_get_panic(def_val: Obj) -> Obj = "lean_array_get_panic";
    }
    match i.to_u64().and_then(|i| a.get(i as usize)) {
        Some(x) => x.clone(),
        None => T::from_obj(lean_array_get_panic(default().into_obj())),
    }
}

impl Builder {
    /// `collideThreads.collideStacks add oldStackIdx`.
    fn collide_stacks(&mut self, add: &Thread, old: &Nat) -> u64 {
        let st = add.stack_table();
        let parent = at(st.prefix(), old, LOption::none);
        let parent = parent.get().map(|p| self.collide_stacks(add, p));
        let zero = || Nat::small(0);
        let old_frame = at(st.frame(), old, zero);
        let old_func = at(add.frame_table().func(), &old_frame, zero);
        let old_str = at(add.func_table().name(), &old_func, zero);
        let s = at(add.string_array(), &old_str, || LString::new(""));
        let str_idx = self.str_idx(s.as_str().to_owned());
        let frame_idx = self.func_idx(str_idx, None);
        self.stack_idx(frame_idx, parent, || {
            (
                at(st.category(), old, zero),
                at(st.subcategory(), old, zero),
            )
        })
    }
    /// `collideThreads thread add`: `add`'s samples, a repeated stack adding to the weight of the
    /// first sample with it.
    fn collide(&mut self, add: &Thread) {
        let samples = add.samples();
        let mut next = Nat::small(0);
        while &next < samples.length() {
            let old = next;
            next = old.add(&Nat::small(1));
            let old_stack = at(samples.stack(), &old, || Nat::small(0));
            let stack_idx = self.collide_stacks(add, &old_stack);
            let w = at(samples.weight(), &old, || Boxed::new(0.0)).get();
            if let Some(&idx) = self.sample_map.get(&stack_idx) {
                self.s_weight[idx as usize] += w;
            } else {
                let t = ms(self.s_time.len() as f64);
                self.s_stack.push(stack_idx);
                self.s_time.push(t);
                self.s_weight.push(w);
                self.s_cpu.push(1.0);
                let i = self.sample_map.len() as u64;
                self.sample_map.insert(stack_idx, i);
            }
        }
    }
}
/// `Profile.collide ps`: the threads of every profile merged into one, samples with the same stack
/// combined.
#[lean_obj::lean_export("Lean.Firefox.Profile.collide")]
pub fn profile_collide(ps: LArray<Profile>) -> LOption<Profile> {
    let ps = &ps;
    let Some(base) = ps.get(0) else {
        return LOption::none();
    };
    let mut b = Builder::new("collided".to_owned());
    for p in ps.iter() {
        for t in p.threads().iter() {
            b.collide(t);
        }
    }
    LOption::some(Profile::mk(
        base.meta().clone(),
        base.libs().clone(),
        LArray::from_vec(vec![b.to_thread()]),
    ))
}

// The `Milliseconds` and `Microseconds` instances: the constants as compiled code builds them
// (a structure of one `Float` is that `Float`).

lean_obj::import! {
    pap fn float_of_scientific_pap() -> lean_obj::closure::Closure = "l_Float_ofScientific___boxed" / 3;
    pap fn float_to_json_pap() -> lean_obj::closure::Closure = "l_Lean_Float_toJson___boxed" / 1;
}

/// A `Float → Float` closure scaling by `k` (`fun s => .mk (s * k)`).
fn scale_closure(k: f64) -> Obj {
    crate::data::data::lsp::closure_fn(1, move |mut a| {
        Boxed::new(Boxed::<f64>::from_obj(a.pop().expect("the float")).get() * k).into_obj()
    })
    .into_obj()
}

/// `instFromJsonMilliseconds`'s `fromJson? j := Milliseconds.mk <$> fromJson? j` (also
/// `instFromJsonMicroseconds`'s, as compiled).
fn from_json_float_closure() -> Obj {
    crate::data::data::lsp::closure_fn(1, |mut a| {
        let j = Json::from_obj(a.pop().expect("the JSON"));
        crate::data::data::json_from_to::float_from_json_q(j).into_obj()
    })
    .into_obj()
}

/// `instance : Coe Float Milliseconds := ⟨fun s => .mk (s * 1000)⟩`.
#[lean_obj::lean_export("Lean.Firefox.instCoeFloatMilliseconds", module = "Lean.Util.Profiler")]
pub fn inst_coe_float_milliseconds() -> Obj {
    scale_closure(1000.0)
}

/// `instance : OfScientific Milliseconds := ⟨fun m s e => .mk (OfScientific.ofScientific m s e)⟩`.
#[lean_obj::lean_export(
    "Lean.Firefox.instOfScientificMilliseconds",
    module = "Lean.Util.Profiler"
)]
pub fn inst_of_scientific_milliseconds() -> Obj {
    float_of_scientific_pap().into_obj()
}

/// `instance : ToJson Milliseconds where toJson x := toJson x.ms`.
#[lean_obj::lean_export("Lean.Firefox.instToJsonMilliseconds", module = "Lean.Util.Profiler")]
pub fn inst_to_json_milliseconds() -> Obj {
    float_to_json_pap().into_obj()
}

/// `instance : FromJson Milliseconds`.
#[lean_obj::lean_export("Lean.Firefox.instFromJsonMilliseconds", module = "Lean.Util.Profiler")]
pub fn inst_from_json_milliseconds() -> Obj {
    from_json_float_closure()
}

/// `instance : Add Milliseconds where add x y := ⟨x.ms + y.ms⟩`: `Float.add` (`lean_float_add`)
/// over the two values, in Rust (spec 002 FR28: no compiled `Float.add` boxed form).
#[lean_obj::lean_export("Lean.Firefox.instAddMilliseconds", module = "Lean.Util.Profiler")]
pub fn inst_add_milliseconds() -> Obj {
    crate::data::data::lsp::closure_fn(2, |a| {
        let x = Boxed::<f64>::from_obj(a[0].clone()).get();
        let y = Boxed::<f64>::from_obj(a[1].clone()).get();
        Boxed::new(x + y).into_obj()
    })
    .into_obj()
}

/// `instance : Coe Float Microseconds := ⟨fun s => .mk (s * 1000000)⟩`.
#[lean_obj::lean_export("Lean.Firefox.instCoeFloatMicroseconds", module = "Lean.Util.Profiler")]
pub fn inst_coe_float_microseconds() -> Obj {
    scale_closure(1000000.0)
}

/// `instance : OfScientific Microseconds`.
#[lean_obj::lean_export(
    "Lean.Firefox.instOfScientificMicroseconds",
    module = "Lean.Util.Profiler"
)]
pub fn inst_of_scientific_microseconds() -> Obj {
    float_of_scientific_pap().into_obj()
}

/// `instance : ToJson Microseconds where toJson x := toJson x.μs`.
#[lean_obj::lean_export("Lean.Firefox.instToJsonMicroseconds", module = "Lean.Util.Profiler")]
pub fn inst_to_json_microseconds() -> Obj {
    float_to_json_pap().into_obj()
}

/// `instance : FromJson Microseconds`.
#[lean_obj::lean_export("Lean.Firefox.instFromJsonMicroseconds", module = "Lean.Util.Profiler")]
pub fn inst_from_json_microseconds() -> Obj {
    from_json_float_closure()
}

/// A boxed `Float` (`lean_box_float`).
fn boxed_float(v: f64) -> lean_obj::Obj {
    use lean_types::containers::BoxedApi as _;
    lean_obj::Value::into_obj(lean_types::Boxed::<f64>::new(v))
}

// The module's boxed `Float` constants (src/Lean/Util/Profiler.lean), closed constants of its
// initializer: each `0.0` boxed.

/// `addTrace.go._boxed_const_1`: `Float.ofScientific 0 true 1`.
#[lean_obj::lean_export(
    "_private.Lean.Util.Profiler.0.Lean.Firefox.addTrace.go._boxed_const_1",
    module = "Lean.Util.Profiler"
)]
pub fn add_trace_go_boxed_const_1() -> lean_obj::Obj {
    boxed_float(0.0)
}

/// `collideSamples`' `opaqueFix₃` specialization's `_boxed_const_1`: `default : Milliseconds`
/// (`UInt64.toFloat 0`).
#[lean_obj::lean_export(
    "WellFounded.opaqueFix₃._at_._private.Lean.Util.Profiler.0.Lean.Firefox.collideThreads.collideSamples.spec_0._redArg._boxed_const_1",
    module = "Lean.Util.Profiler"
)]
pub fn collide_samples_boxed_const_1() -> lean_obj::Obj {
    boxed_float(0.0)
}

/// `Profile.export`'s `qsort.sort` specialization's `_closed_0._boxed_const_1`: `Float.ofNat 0`
/// (`getFirstStart?`'s `0`).
#[lean_obj::lean_export(
    "_private.Init.Data.Array.QSort.Basic.0.Array.qsort.sort._at_.Lean.Firefox.Profile.export.spec_6._redArg._closed_0._boxed_const_1",
    module = "Lean.Util.Profiler"
)]
pub fn export_qsort_boxed_const_1() -> lean_obj::Obj {
    boxed_float(0.0)
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr2(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr2";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Firefox.categories", module = "Lean.Util.Profiler")] pub c_l_lean_firefox_categories "Lean.Firefox.categories" = {
        let v643_x_1 = c_l_lean_firefox_categories_closed_3();
        let v643_x_2 = s("green");
        let v641_x_1 = s("Kernel");
        let v643_x_3 = f_l_lean_name_mkstr1(v641_x_1.clone());
        let v644_x_1 = ctor(0, [v643_x_3.clone(), v643_x_2.clone(), v643_x_1.clone()], 0).finish();
        let v639_x_1 = c_l_lean_firefox_categories_closed_3();
        let v639_x_2 = s("yellow");
        let v637_x_1 = s("Meta");
        let v639_x_3 = f_l_lean_name_mkstr1(v637_x_1.clone());
        let v644_x_2 = ctor(0, [v639_x_3.clone(), v639_x_2.clone(), v639_x_1.clone()], 0).finish();
        let v635_x_1 = c_l_lean_firefox_categories_closed_3();
        let v635_x_2 = s("red");
        let v633_x_1 = c_l_lean_firefox_categories_closed_5();
        let v635_x_3 = f_l_lean_name_mkstr1(v633_x_1.clone());
        let v644_x_3 = ctor(0, [v635_x_3.clone(), v635_x_2.clone(), v635_x_1.clone()], 0).finish();
        let v632_x_1 = c_l_lean_firefox_categories_closed_3();
        let v632_x_2 = s("brown");
        let v630_x_1 = s("block");
        let v630_x_2 = c_l_lean_firefox_categories_closed_5();
        let v632_x_3 = f_l_lean_name_mkstr2(v630_x_2.clone(), v630_x_1.clone());
        let v644_x_4 = ctor(0, [v632_x_3.clone(), v632_x_2.clone(), v632_x_1.clone()], 0).finish();
        let v648_x_1 = c_l_lean_firefox_categories_closed_3();
        let v648_x_2 = c_l_lean_firefox_categories_closed_2();
        let v647_x_1 = s("async");
        let v647_x_2 = c_l_lean_firefox_categories_closed_5();
        let v648_x_3 = f_l_lean_name_mkstr2(v647_x_2.clone(), v647_x_1.clone());
        let v644_x_5 = ctor(0, [v648_x_3.clone(), v648_x_2.clone(), v648_x_1.clone()], 0).finish();
        let v645_x_1 = c_l_lean_firefox_categories_closed_3();
        let v645_x_2 = c_l_lean_firefox_categories_closed_2();
        let v629_x_1 = s("Other");
        let v645_x_3 = f_l_lean_name_mkstr1(v629_x_1.clone());
        let v644_x_6 = ctor(0, [v645_x_3.clone(), v645_x_2.clone(), v645_x_1.clone()], 0).finish();
        let _x_7 = nat(6);
        let v644_x_8 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        let v644_x_9 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v644_x_8.clone()).push(v644_x_6.clone()));
        let v644_x_10 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v644_x_9.clone()).push(v644_x_5.clone()));
        let v644_x_11 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v644_x_10.clone()).push(v644_x_4.clone()));
        let v644_x_12 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v644_x_11.clone()).push(v644_x_3.clone()));
        let v644_x_13 = obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v644_x_12.clone()).push(v644_x_2.clone()));
        obj(<lean_obj::LArray<lean_obj::Obj> as lean_obj::Value>::from_obj(v644_x_13.clone()).push(v644_x_1.clone()))
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_firefox_categories_closed_2 "Lean.Firefox.categories._closed_2" = { s("gray") } }
    lean_obj::lean_const! { pub(crate) c_l_lean_firefox_categories_closed_3 "Lean.Firefox.categories._closed_3" = { let _x_1 = nat(0); obj(lean_obj::LArray::<lean_obj::Obj>::new()) } }
    lean_obj::lean_const! { pub(crate) c_l_lean_firefox_categories_closed_5 "Lean.Firefox.categories._closed_5" = { s("Elab") } }
}
