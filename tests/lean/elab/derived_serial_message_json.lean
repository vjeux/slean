import Lean
/-!
spec 002 FR17: derived JSON of a structure extending a generic parent at concrete arguments
(`SerialMessage extends BaseMessage String`, lean-derive's): the parent's fields flattened in,
its type parameter replaced by `String`.
-/
open Lean

def m : SerialMessage := { fileName := "a.lean", pos := ⟨1, 2⟩, endPos := some ⟨3, 4⟩, severity := .warning, caption := "c", data := "hello", kind := `k }
#eval toJson m
#eval toJson ({ m with endPos := none, keepFullRange := true, isSilent := true } : SerialMessage)
#eval (fromJson? (toJson m) : Except String SerialMessage).map (·.data)
#eval (fromJson? (toJson m) : Except String SerialMessage).map (fun s => toJson s == toJson m)
#eval (fromJson? (Json.parse "{\"fileName\": \"x\"}" |>.toOption.get!) : Except String SerialMessage).map (·.data)
