import Lean
open Lean

/-! spec 004 FR3 (meta-match batch 23): `NameHashSet.filter`, its result's element order
(the buckets filtered in place) included. -/

#eval
  let s : NameHashSet := (List.range 40).foldl (init := {}) fun s i =>
    s.insert (Name.mkSimple s!"n{i}")
  let t := s.filter fun n => n.toString.length % 2 == 0
  (t.toList.map toString, t.size, (s.filter fun _ => false).size)
