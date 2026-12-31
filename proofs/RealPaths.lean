/-!
# The modules of a search path, by one question for each directory (spec 014 FR16, spec 006 FR19)

Which modules there are for `leanchecker`, Lean asks file by file: `searchModuleNameOfFileName` takes the file's real path and that of each directory
of the search path in turn, and the first one that the file lies under says its name. A real path is a question for each directory above. slean's
`modules_in` asks a file whether it's a link, and each directory for its real path once.

Proved for every file system, every search path and all files that are listed, in their order: `modules_in` gives what Lean's function gives, with
`IO.FS.realPath` as slean has it (`modules_right`).

* `walk_there`: what is no link lies in its directory's real path, by its own name. `walk_not_there`, `walk_no_dir`: what isn't there has no real path.
* `at_right`: so the directory's real path and the name are the file's real path. A module that a pack holds isn't on the disk: its real path is that
  of the nearest directory above that's there, and the names below it (`up`), whose last name can be put behind just as well.
* `asked_right`: what's remembered of a directory is what would be answered again.
* `search_right`: the real paths of the search path's directories are the same for each file, and one that has none has no file.

## What it takes for granted, and who sees to that

* **The files stay as they are** while they're gone through. Lean's way asks one after the other, too.
* **A path is the list of its names**, as `std::path` has it: more than one separator is one, and a `.` changes nothing. (An empty text is no path:
  `realpath` has no answer for it, on either side.)
* **`realpath` goes down the names, one after the other**, `.` and `..` as they say, and a link where it leads (`walk`; POSIX, `realpath(3)`).
  How many links it follows is the system's own number: any will do.
* **What has something in it is a directory** (`IsTree`).
* **What's listed is on the disk, or a pack holds it** (`Listed`: `find_all_with_ext`), and its last name is no `.` or `..` (no directory lists these).
  (On Windows, what can be opened and has no path there, such as `NUL`, has the name that it was asked by for its real path. No directory lists such a thing.)
* **The name that a file has under a directory** is found by one function on both sides (`under`: `name_under`), whatever it says.

| here | in the code | as read |
|---|---|---|
| `modules`, `asked`, `place` | `ports/slean-lean/src/data/util/path.rs` `modules_in` | `f0e1f37d` |
| `under` | `ports/slean-lean/src/data/util/path.rs` `name_under` | `ce77979c` |
| `realPath` | `engines/slean-rt-core/src/io.rs` `lean_io_realpath` | `a5b7e67f` |
| `realPath`: `up` | `engines/slean-rt-core/src/io.rs` `virtual_realpath` | `4f5e81ee` |

`search` is Lean's `searchModuleNameOfFileName` over its `moduleNameOfFileName` (`Lean/Util/Path.lean`, 4.33.1 to 4.37.1), written out: a directory that
gives an error is passed over. A module that a pack holds has no file: Lean's function never sees one, and what's said here of it is what slean says.
-/

namespace RealPaths

/-- A place on the disk: the names that lead there from the root. -/
abbrev Place := List String

/-- What there is at a place. -/
inductive Node where
  | dir
  | file
  /-- A symbolic link, and the names that it leads to: from the root, or from its own directory. -/
  | link (fromRoot : Bool) (to : List String)

/-- What has something in it is no file. -/
def IsTree (disk : Place → Option Node) : Prop := ∀ p name, disk p = some .file → disk (p ++ [name]) = none

variable (disk : Place → Option Node)

/-- `realpath`: down the names `rest` from the directory `here`, whose place is real already, by at most `links` links. -/
def walk (links : Nat) (here : Place) (rest : List String) : Option Place :=
  match rest with
  | [] => some here
  | name :: rest =>
    if name = "." then walk links here rest
    else if name = ".." then walk links here.dropLast rest
    else match disk (here ++ [name]) with
      | none => none
      | some .file => if rest = [] then some (here ++ [name]) else none
      | some .dir => walk links (here ++ [name]) rest
      | some (.link fromRoot to) =>
        match links with
        | 0 => none
        | links + 1 => walk links (if fromRoot then [] else here) (to ++ rest)
termination_by (links, rest.length)

/-- What isn't there has no real path: nor has what's in it. -/
theorem walk_no_dir (links here rest) (name : String) (h : walk disk links here rest = none) :
    walk disk links here (rest ++ [name]) = none := by
  fun_induction walk disk links here rest with
  | case1 => simp at h
  | case2 links here rest ih => simpa [walk] using ih h
  | case3 links here rest _ ih => simpa [walk] using ih h
  | case4 links here n rest a b d => simp [walk, a, b, d]
  | case5 => simp at h
  | case6 links here n rest a b d e => simp [walk, a, b, d]
  | case7 links here n rest a b d ih => simpa [walk, a, b, d] using ih h
  | case8 here n rest a b r to d => simp [walk, a, b, d]
  | case9 here n rest a b r to d links ih => simpa [walk, a, b, d] using ih h

theorem walk_not_there (links here rest) (name : String) {d : Place} (a : name ≠ ".") (b : name ≠ "..")
    (h : walk disk links here rest = some d) (no : disk (d ++ [name]) = none) : walk disk links here (rest ++ [name]) = none := by
  fun_induction walk disk links here rest with
  | case1 links here => simp only [Option.some.injEq] at h; subst h; simp [walk, a, b, no]
  | case2 links here rest ih => simpa [walk] using ih h
  | case3 links here rest _ ih => simpa [walk] using ih h
  | case4 => simp at h
  | case5 links here n a' b' d' => simp [walk, a', b', d']
  | case6 => simp at h
  | case7 links here n rest a' b' d' ih => simpa [walk, a', b', d'] using ih h
  | case8 => simp at h
  | case9 here n rest a' b' r to d' links ih => simpa [walk, a', b', d'] using ih h

/-- What's there and no link lies in its directory's real path, by its own name. -/
theorem walk_there (tree : IsTree disk) (links here rest) (name : String) {d : Place} {n : Node} (a : name ≠ ".") (b : name ≠ "..")
    (h : walk disk links here rest = some d) (is : disk (d ++ [name]) = some n) (no : ∀ r to, n ≠ .link r to) :
    walk disk links here (rest ++ [name]) = some (d ++ [name]) := by
  fun_induction walk disk links here rest with
  | case1 links here =>
    simp only [Option.some.injEq] at h; subst h
    cases n with
    | dir => simp [walk, a, b, is]
    | file => simp [walk, a, b, is]
    | link r to => exact absurd rfl (no r to)
  | case2 links here rest ih => simpa [walk] using ih h
  | case3 links here rest _ ih => simpa [walk] using ih h
  | case4 => simp at h
  | case5 links here m a' b' d' =>
    simp only [Option.some.injEq] at h; subst h
    exact absurd (is.symm.trans (tree _ name d')) (by simp)
  | case6 => simp at h
  | case7 links here m rest a' b' d' ih => simpa [walk, a', b', d'] using ih h
  | case8 => simp at h
  | case9 here m rest a' b' r to d' links ih => simpa [walk, a', b', d'] using ih h

/-! ## A path: the names from where one stands (`start`: the root, or the current directory) -/

variable (links : Nat) (start : Place) (held : List String → Bool)

/-- What's below `dir` by the name `name` (`Path::file_name`: a `.` is no name, and `..` has none). -/
def below (dir : Option Place) (name : String) : Option Place :=
  if name = "." then dir else if name = ".." then none else dir.map (· ++ [name])

/-- `virtual_realpath`: the real path of the nearest one above that has one, and the names below it. The names come from the last one up. -/
def up : List String → Option Place
  | [] => walk disk links start []
  | name :: above => (walk disk links start (name :: above).reverse).or (below (up above) name)

/-- `IO.FS.realPath`, as slean has it: a module that a pack holds has one, too. -/
def realPath (path : List String) : Option Place :=
  (walk disk links start path).or (if held path then up disk links start path.reverse else none)

/-- What `IO.FS.symlinkMetadata` says that `dir/name` is. -/
def lstat (dir : List String) (name : String) : Option Node :=
  (walk disk links start dir).bind fun d => disk (d ++ [name])

/-- The place of `dir/name` in `modules_in`, where the directory's real path is `up`. -/
def place (dir : List String) (name : String) : Option Place :=
  match lstat disk links start dir name with
  | some (.link _ _) => realPath disk links start held (dir ++ [name])
  | _ => (up disk links start dir.reverse).map (· ++ [name])

/-- A file that `find_all_with_ext` lists. -/
structure Listed (dir : List String) (name : String) : Prop where
  is : lstat disk links start dir name ≠ none ∨ held (dir ++ [name]) = true
  noDot : name ≠ "."
  noDots : name ≠ ".."

theorem up_of_walk {dir : List String} {d : Place} (h : walk disk links start dir = some d) : up disk links start dir.reverse = some d := by
  rcases e : dir.reverse with _ | ⟨name, above⟩
  · have : dir = [] := by simpa using e
    subst this; simpa [up] using h
  · have : dir = (name :: above).reverse := by simp [← e]
    subst this; simp only [up, h, Option.some_or]

theorem at_right (tree : IsTree disk) {dir name} (l : Listed disk links start held dir name) :
    place disk links start held dir name = realPath disk links start held (dir ++ [name]) := by
  have last : up disk links start (dir ++ [name]).reverse
      = (walk disk links start (dir ++ [name])).or ((up disk links start dir.reverse).map (· ++ [name])) := by
    simp [up, below, l.noDot, l.noDots]
  unfold place
  cases s : lstat disk links start dir name with
  | none =>
    have served := l.is.resolve_left (by simp [s])
    have none_ : walk disk links start (dir ++ [name]) = none := by
      cases w : walk disk links start dir with
      | none => exact walk_no_dir disk links start dir name w
      | some d => exact walk_not_there disk links start dir name l.noDot l.noDots w (by simpa [lstat, w] using s)
    unfold realPath
    rw [none_, last, none_]
    simp [served]
  | some n =>
    cases w : walk disk links start dir with
    | none => simp [lstat, w] at s
    | some d =>
      have is : disk (d ++ [name]) = some n := by simpa [lstat, w] using s
      cases n with
      | link r to => rfl
      | dir => simp [up_of_walk disk links start w, realPath, walk_there disk tree links start dir name l.noDot l.noDots w is (by simp)]
      | file => simp [up_of_walk disk links start w, realPath, walk_there disk tree links start dir name l.noDot l.noDots w is (by simp)]

/-! ## What's remembered of the directories -/

/-- The directories that were asked about, the last one first, with what was said. -/
abbrev Asked := List (List String × Option Place)

def Asked.Right (m : Asked) : Prop := ∀ dir is, m.lookup dir = some is → is = up disk links start dir

/-- `modules_in`'s `real`: the directory by its names from the last one up. -/
def asked (m : Asked) : List String → Option Place × Asked
  | [] => match m.lookup [] with
    | some is => (is, m)
    | none => let is := walk disk links start []; (is, ([], is) :: m)
  | name :: above => match m.lookup (name :: above) with
    | some is => (is, m)
    | none => match realPath disk links start held (name :: above).reverse with
      | some is => (some is, (name :: above, some is) :: m)
      | none =>
        let (is, m) := asked m above
        let is := below is name
        (is, (name :: above, is) :: m)

theorem right_cons {m : Asked} (r : m.Right disk links start) {dir is} (h : is = up disk links start dir) :
    Asked.Right disk links start ((dir, is) :: m) := by
  intro d is' l
  by_cases e : d = dir
  · subst e; simp at l; rw [← l, h]
  · have e : (d == dir) = false := by simpa using e
    exact r d is' (by simpa [List.lookup_cons, e] using l)

theorem realPath_up {path : List String} {d : Place} (h : realPath disk links start held path = some d) : up disk links start path.reverse = some d := by
  unfold realPath at h
  cases w : walk disk links start path with
  | some d' => rw [w] at h; simp at h; subst h; exact up_of_walk disk links start w
  | none => rw [w] at h; simp at h; exact h.2

theorem asked_right (dir : List String) (m : Asked) (r : m.Right disk links start) :
    (asked disk links start held m dir).1 = up disk links start dir ∧ (asked disk links start held m dir).2.Right disk links start := by
  induction dir generalizing m with
  | nil =>
    unfold asked
    cases l : m.lookup [] with
    | some is => exact ⟨r _ _ l, r⟩
    | none => exact ⟨rfl, right_cons disk links start r rfl⟩
  | cons name above ih =>
    unfold asked
    cases l : m.lookup (name :: above) with
    | some is => exact ⟨r _ _ l, r⟩
    | none =>
      cases h : realPath disk links start held (name :: above).reverse with
      | some is =>
        have h := realPath_up disk links start held h
        rw [List.reverse_reverse] at h
        exact ⟨h.symm, right_cons disk links start r h.symm⟩
      | none =>
        have ⟨a, b⟩ := ih m r
        have w : walk disk links start (name :: above).reverse = none := by
          unfold realPath at h; exact (Option.or_eq_none_iff.mp h).1
        have e : below (asked disk links start held m above).1 name = up disk links start (name :: above) := by
          rw [a]; conv => rhs; unfold up
          rw [w]; rfl
        exact ⟨e, right_cons disk links start b e⟩

/-! ## The modules -/

-- The name that a file has under a directory, both by their real paths; none if it isn't under it.
variable {Module : Type} (under : Place → Place → Option Module)

/-- Lean's `searchModuleNameOfFileName`: `moduleNameOfFileName` under each directory of the search path, until one says a name. -/
def search (roots : List (List String)) (path : List String) : Option Module :=
  roots.findSome? fun root => do under (← realPath disk links start held path) (← realPath disk links start held root)

theorem search_right (roots path) :
    search disk links start held under roots path
      = (realPath disk links start held path).bind fun file => (roots.filterMap (realPath disk links start held)).findSome? (under file) := by
  unfold search
  cases f : realPath disk links start held path with
  | none => induction roots with
    | nil => rfl
    | cons r rs ih => simp
  | some file => induction roots with
    | nil => rfl
    | cons r rs ih =>
      cases e : realPath disk links start held r with
      | none => simpa [e] using ih
      | some root =>
        cases u : under file root with
        | none => simpa [e, u] using ih
        | some name => simp [e, u]

/-- `modules_in`: the files one after the other, each `dir/name`, with what's remembered; `roots` are the real paths of the search path's directories. -/
def modules (roots : List Place) (m : Asked) : List (List String × String) → List Module
  | [] => []
  | (dir, name) :: files =>
    let isLink := match lstat disk links start dir name with | some (.link _ _) => true | _ => false
    let (file, m) :=
      if isLink then (realPath disk links start held (dir ++ [name]), m)
      else let (d, m) := asked disk links start held m dir.reverse; (d.map (· ++ [name]), m)
    (file.bind fun file => roots.findSome? (under file)).toList ++ modules roots m files

/-- `modules_in` gives what Lean's function says of each file, in the order in which they're listed. -/
theorem modules_right (tree : IsTree disk) (roots : List (List String)) (files : List (List String × String))
    (l : ∀ f ∈ files, Listed disk links start held f.1 f.2) (m : Asked) (r : m.Right disk links start) :
    modules disk links start held under (roots.filterMap (realPath disk links start held)) m files
      = files.filterMap fun f => search disk links start held under roots (f.1 ++ [f.2]) := by
  have cons (g : List String × String → Option Module) f fs : (f :: fs).filterMap g = (g f).toList ++ fs.filterMap g := by
    cases h : g f <;> simp [h]
  induction files generalizing m with
  | nil => rfl
  | cons f files ih =>
    obtain ⟨dir, name⟩ := f
    have ih := ih fun f h => l f (List.mem_cons_of_mem _ h)
    have right := at_right disk links start held tree (l _ List.mem_cons_self)
    have ⟨a, b⟩ := asked_right disk links start held dir.reverse m r
    rw [cons, search_right, ← right]
    unfold modules place
    rcases s : lstat disk links start dir name with _ | _ | _ | _ <;> simp [a, ih _ b, ih _ r]

end RealPaths

#print axioms RealPaths.modules_right
