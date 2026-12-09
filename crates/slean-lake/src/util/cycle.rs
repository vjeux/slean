//! Port of Lake's `Lake.Util.Cycle` (`src/lake/Lake/Util/Cycle.lean`): printing a dependency
//! cycle. The call-stack and cycle classes' instances are the original's. Lake code is not under
//! a heartbeat budget.

#![forbid(unsafe_code)]

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::List;
use lean_types::containers::ListApi;
use lean_types::init::data::to_string::basic::ToString as LToString;

/// `Lake.formatCycle cycle`: each element indented by two spaces, one per line; `ToString` has
/// one method, so its instance is that method's closure.
pub fn format_cycle(to_string: LToString<Obj>, cycle: Obj) -> LString {
    let f = Closure::from_obj(to_string.into_obj());
    let cycle = List::<Obj>::from_obj(cycle);
    let lines: Vec<String> = cycle
        .iter()
        .map(|k| format!("  {}", LString::from_obj(f.apply1(k.clone())).as_str()))
        .collect();
    LString::new(&lines.join("\n"))
}
