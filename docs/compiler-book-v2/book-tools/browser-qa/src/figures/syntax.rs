//! Independent geometry and arithmetic for the parsing chapter. Expectations are not imported from the JS factories.
use super::*;
pub(super) fn run(q: &mut Qa, id: &str) -> R<Value> {
    let opening = scene(q, id, "opening")?;
    match id {
        "2.1" => {
            let a=js(&q.b,id,"return [...f.querySelectorAll('svg [data-token]')].map(g=>[g.dataset.token,+g.dataset.start,+g.dataset.end,g.querySelector('rect')?.getBoundingClientRect().width>0])",vec![])?;
            ensure(
                a == json!([
                    ["def", 0, 3, true],
                    ["two", 4, 7, true],
                    [":=", 8, 10, true],
                    ["1", 11, 12, true],
                    ["+", 13, 14, true],
                    ["1", 15, 16, true]
                ]),
                format!("syntax token spans {a}"),
            )?;
            Ok(a)
        }
        "2.3" => {
            let a=js(&q.b,id,"return [...f.querySelectorAll('[data-character=y]')].map(g=>[+g.dataset.column,g.querySelector('rect').getBoundingClientRect().left])",vec![])?;
            let r = a.as_array().ok_or("column rows")?;
            ensure(
                r.len() == 3
                    && r[0][0] == 15
                    && r[1][0] == 10
                    && r[2][0] == 11
                    && r[0][1].as_f64() > r[2][1].as_f64()
                    && r[2][1].as_f64() > r[1][1].as_f64(),
                format!("expected three physical y positions {a}"),
            )?;
            Ok(a)
        }
        "2.8" => {
            let a=js(&q.b,id,"return [...f.querySelectorAll('[data-role=operator-tree]')].map(g=>[g.querySelector('[data-role=root] text').textContent,g.querySelector('[data-role=nested] text').textContent])",vec![])?;
            ensure(
                a == json!([["×", "+"], ["+", "×"]])
                    && has_num(&opening, 71)
                    && has_num(&opening, 66),
                format!("precedence pairs {a}"),
            )?;
            Ok(a)
        }
        "2.2" | "2.4" | "2.5" => {
            let ctl = control(&q.b, id, TOGGLE, 0)?;
            let get_pose = |q: &Qa| {
                match id{"2.2"=>js(&q.b,id,"const g=f.querySelector('[data-role=operator-tree]'),mid=x=>{const b=x.getBoundingClientRect();return b.x+b.width/2};return mid(g.querySelector('[data-role=nested]'))<mid(g.querySelector('[data-role=root]'))?'left':'right'",vec![]),"2.4"=>js(&q.b,id,"const g=f.querySelector('[data-role=binding-edge]'),l=g.querySelector('line');return [g.dataset.target,+l.getAttribute('x2')<+l.getAttribute('x1')]",vec![]),_=>js(&q.b,id,"return [...f.querySelectorAll('[data-role=stack-chain]')].map(g=>[g.dataset.storage,g.querySelectorAll('[data-filled=true]').length])",vec![])}
            };
            let p0 = get_pose(q)?;
            q.b.click(ctl)?;
            q.b.paint()?;
            let changed = scene(q, id, "alternate")?;
            let p1 = get_pose(q)?;
            let d = change(&opening, &changed, id)?;
            let (expected0, expected1) = match id {
                "2.2" => (json!("left"), json!("right")),
                "2.4" => (json!(["global", true]), json!(["local", false])),
                _ => (
                    json!([["original", 7]]),
                    json!([["original", 6], ["copy", 7]]),
                ),
            };
            ensure(
                p0 == expected0 && p1 == expected1,
                format!("{id}: physical poses {p0}, {p1}"),
            )?;
            key(&q.b, control(&q.b, id, TOGGLE, 0)?, " ")?;
            let back = scene(q, id, "keyboard restore")?;
            ensure(
                geometry_diff(&opening, &back)? == 0,
                "geometry not restored",
            )?;
            Ok(json!({"before":p0,"after":p1,"changedShapes":d}))
        }
        "2.6" | "2.7" => {
            let r = control(&q.b, id, RANGE, 0)?;
            key(&q.b, r.clone(), "\u{e011}")?;
            let one = scene(q, id, "minimum")?;
            let shape = |q: &Qa| {
                if id == "2.6" {
                    js(&q.b,id,"return ['construction-area','single-file'].map(k=>{const e=f.querySelector('[data-role='+k+']'),b=e.getBoundingClientRect();return [+e.dataset.bytes,b.width*b.height]})",vec![])
                } else {
                    js(&q.b,id,"const t=f.querySelector('[data-role=from-checkpoint]'),u=f.querySelector('[data-role=interval-zoom]');return [+t.dataset.from,+t.dataset.to,+u.dataset.tail,u.getBoundingClientRect().width]",vec![])
                }
            };
            let lo = shape(q)?;
            key(&q.b, r, "\u{e010}")?;
            let end = scene(q, id, "maximum")?;
            let hi = shape(q)?;
            let d = change(&one, &end, id)?;
            if id == "2.6" {
                let ratio = hi[0][1].as_f64().unwrap() / lo[0][1].as_f64().unwrap();
                ensure(
                    lo[0][0] == 2925000
                        && hi[0][0] == 187200000
                        && lo[1][0] == 9750
                        && hi[1][0] == 78000
                        && (ratio - 64.0).abs() < 0.5,
                    format!("LF line-table construction, areas ratio {ratio}, {lo}, {hi}"),
                )?;
            } else {
                ensure(
                    lo[0] == 0
                        && lo[1] == 0
                        && lo[2] == 0
                        && hi[0] == 33792
                        && hi[1] == 34000
                        && hi[2] == 208
                        && hi[3].as_f64().unwrap_or(0.) > 10.,
                    format!("checkpoint tail {lo}, {hi}"),
                )?;
            }
            Ok(json!({"min":lo,"max":hi,"changedShapes":d}))
        }
        _ => unregistered(id),
    }
}
