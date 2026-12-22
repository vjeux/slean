fn main() {
    let p = std::env::args().nth(1).unwrap();
    let pack = slean_pack::adapter::open_mapped(std::path::Path::new(&p)).unwrap();
    let tt = slean_pack::terms::TermTables::of(&pack).unwrap();
    println!(
        "names {} levels {} exprs {} side(strs,lists,nats,mdatas,syntaxes) {:?} values {} consts {} modules {} lists {}",
        tt.n_names,
        tt.n_levels,
        tt.n_exprs,
        tt.side_counts(),
        pack.values().unwrap().len(),
        pack.consts().unwrap().len(),
        pack.modules().unwrap().len(),
        pack.lists().unwrap().len()
    );
    let parts = slean_pack::adapter::part_infos(&pack).unwrap();
    println!("parts {} first {:?}", parts.len(), &parts[0]);
    let mut kinds = [0u64; 5];
    let v = pack.values().unwrap();
    let (mut refs, mut sc) = (0u64, 0u64);
    for i in 0..v.len() {
        let r = v.get(i).unwrap();
        kinds[r.kind as usize] += 1;
        refs += r.len() as u64;
        sc += r.scalars.len() as u64;
    }
    println!(
        "value kinds ctor,array,sarray,thunk,nat {:?} refs {} scalars {}",
        kinds, refs, sc
    );
}
