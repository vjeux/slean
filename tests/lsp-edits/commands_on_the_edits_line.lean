-- spec 043 FR24: a command behind the edited one on its line moves by letters, not by bytes, and says where it stands
-- itself; one that's the first on its line keeps its columns, however far it's indented.
theorem a : "é".length = 1 := by rfl theorem b : 2 = 3 := by rfl
#check a
namespace N
  theorem c : 1 = 1 := by
    rfl
  theorem d : 4 = 5 := by rfl
  example : 6 = 7 := by rfl
end N
-- lsp-edits: next version
-- spec 043 FR24: a command behind the edited one on its line moves by letters, not by bytes, and says where it stands
-- itself; one that's the first on its line keeps its columns, however far it's indented.
theorem a : "é".length  =  1 := by rfl theorem b : 2 = 3 := by rfl
#check a
namespace N
  theorem c : 1 = 1 := by
    rfl
  theorem d : 4 = 5 := by rfl
  example : 6 = 7 := by rfl
end N
-- lsp-edits: next version
-- spec 043 FR24: a command behind the edited one on its line moves by letters, not by bytes, and says where it stands
-- itself; one that's the first on its line keeps its columns, however far it's indented.
theorem a : "ab".length =  2 := by rfl theorem b : 2 = 3 := by rfl
#check a
namespace N
  theorem c : 1 = 1 := by
    rfl
  theorem d : 4 = 5 := by rfl
  example : 6 = 7 := by rfl
end N
-- lsp-edits: next version, spliced
-- spec 043 FR24: a command behind the edited one on its line moves by letters, not by bytes, and says where it stands
-- itself; one that's the first on its line keeps its columns, however far it's indented.
theorem a : "ab".length =  2 := by rfl theorem b : 2 = 3 := by rfl
#check a
namespace N
  theorem c : 1 = 1 := by
    skip
    rfl
  theorem d : 4 = 5 := by rfl
  example : 6 = 7 := by rfl
end N
-- lsp-edits: next version, spliced
-- spec 043 FR24: a command behind the edited one on its line moves by letters, not by bytes, and says where it stands
-- itself; one that's the first on its line keeps its columns, however far it's indented.
theorem a : "ab".length =  2 := by rfl theorem b : 2 = 3 := by rfl
#check a
namespace N
  theorem c : 1 = 1 := by
    rfl
  theorem d : 4 = 5 := by rfl
  example : 6 = 7 := by rfl
end N
