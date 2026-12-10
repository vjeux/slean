//! Lean/Util/Trace.lean: trace class registration and the option checks that are not generic in
//! the monad (`registerTraceClass`, `checkTraceOption`, `trace.profiler.isExporting`,
//! `trace.profiler.threshold.unitAdjusted`).

use crate::data::options::{get_bool, get_nat, name};
use lean_containers::HashSetExt;
use lean_obj::{LString, Obj};
use lean_types::init::prelude::{Name, NameView};
use lean_types::lean::data::kv_map::{DataValue, DataValueApi, DataValueView};
use lean_types::lean::data::options::{OptionDecl, OptionDeclApi, Options, OptionsApi};
use lean_types::lean_std::data::hash_set::basic::HashSet;
use lean_types::prelude::*;

type IoError = lean_types::init::system::io_error::Error;

fn trace_name(cls: &Name) -> Name {
    lean_calls::init::prelude::name_append(name("trace"), cls.clone())
}
/// `Options.get? opts opt` at `Bool`.
fn get_bool_q(opts: &Options, k: &Name) -> Option<bool> {
    match crate::data::options::find_q(opts, k)
        .get()
        .map(|v| v.view())
    {
        Some(DataValueView::OfBool { v }) => Some(v),
        _ => None,
    }
}
/// `checkTraceOption inherited opts cls`: `trace.cls` set, or inherited from a set ancestor
/// through classes registered as inherited.
pub fn check_trace_option(inherited: &HashSet<Name>, opts: &Options, cls: Name) -> bool {
    if !opts.has_trace() {
        return false;
    }
    check_trace_option_go(inherited, opts, &trace_name(&cls))
}

/// `checkTraceOption.go opt`: `opts.get? opt`, else for `.str parent _` whether it is inherited and
/// its parent is enabled, else false.
pub fn check_trace_option_go(inherited: &HashSet<Name>, opts: &Options, opt: &Name) -> bool {
    let mut opt = opt.clone();
    loop {
        if let Some(enabled) = get_bool_q(opts, &opt) {
            return enabled;
        }
        let parent = match opt.view() {
            NameView::Str { pre, .. } => pre.clone(),
            _ => return false,
        };
        if !inherited.contains(&opt) {
            return false;
        }
        opt = parent;
    }
}
/// `trace.profiler.isExporting opts`: profiler data kept for `trace.profiler.output` or
/// `trace.profiler.serve`.
pub fn profiler_is_exporting(opts: &Options) -> bool {
    let output = matches!(
        crate::data::options::find_q(opts, &name("trace.profiler.output"))
            .get()
            .map(|v| v.view()),
        Some(DataValueView::OfString { .. })
    );
    output || get_bool(opts, &name("trace.profiler.serve"), false)
}
/// `trace.profiler.threshold.unitAdjusted o`: heartbeats, or milliseconds as seconds.
pub fn profiler_threshold_unit_adjusted(o: &Options) -> f64 {
    let t = get_nat(o, &name("trace.profiler.threshold"), 10);
    let t = match t.to_u64() {
        Some(v) => v as f64,
        None => t.limbs().map_or(0.0, |l| {
            l.iter()
                .rev()
                .fold(0.0, |acc, &x| acc * 18446744073709551616.0 + x as f64)
        }),
    };
    if get_bool(o, &name("trace.profiler.useHeartbeats"), false) {
        t
    } else {
        t / 1000.0
    }
}
/// `registerTraceClass traceClassName inherited ref`: the `trace.*` option, and the class among
/// the inherited ones when asked.
pub fn register_trace_class(
    trace_class_name: Name,
    inherited: bool,
    r#ref: Name,
) -> Result<Obj, IoError> {
    let option_name = trace_name(&trace_class_name);
    crate::data::options::register_option(
        option_name.clone(),
        OptionDecl::mk(
            option_name.clone(),
            r#ref,
            DataValue::of_bool(false),
            LString::new("enable/disable tracing for the given module and submodules"),
            lean_types::Option::none(),
        ),
    )?;
    if inherited {
        let r = lean_obj::monad::LeanRef::<HashSet<Name>>::new(
            lean_calls::lean::util::trace::INHERITED_TRACE_OPTIONS
                .get()
                .clone(),
        )
        .expect("inheritedTraceOptions: an IO.Ref");
        r.modify(|s| s.insert(option_name));
    }
    Ok(Obj::boxed(0))
}
