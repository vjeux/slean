import Lean
-- spec 043 FR30: a docstring's parser writes the line of a mistake into its message, and `#guard_msgs` compares the message. A line more above makes it another one. (The last one's has the file's name, too, and is said.)
set_option doc.verso true
theorem above : 1 = 1 := rfl
/--
error: unterminated code block opened on line 10; expected '```'
-/
#guard_msgs in
/--
```lean
code
-/
def unclosedCode := 0
/--
error: expected closing '```' for the code block opened on line 19 at column 0
-/
#guard_msgs in
/--
```
code
 ```
-/
def codeClosedFurtherIn := 0
/--
error: unterminated directive opened on line 29; expected ':::'
-/
#guard_msgs in
/--
:::note
text
-/
def unclosedDirective := 0
/--
{lean}`1 +`
-/
def noTerm := 0
theorem below : 2 = 2 := rfl
-- lsp-edits: next version
import Lean
-- spec 043 FR30: a docstring's parser writes the line of a mistake into its message, and `#guard_msgs` compares the message. A line more above makes it another one. (The last one's has the file's name, too, and is said.)
set_option doc.verso true
-- a line more
theorem above : 1 = 1 := rfl
/--
error: unterminated code block opened on line 10; expected '```'
-/
#guard_msgs in
/--
```lean
code
-/
def unclosedCode := 0
/--
error: expected closing '```' for the code block opened on line 19 at column 0
-/
#guard_msgs in
/--
```
code
 ```
-/
def codeClosedFurtherIn := 0
/--
error: unterminated directive opened on line 29; expected ':::'
-/
#guard_msgs in
/--
:::note
text
-/
def unclosedDirective := 0
/--
{lean}`1 +`
-/
def noTerm := 0
theorem below : 2 = 2 := rfl
-- lsp-edits: next version
import Lean
-- spec 043 FR30: a docstring's parser writes the line of a mistake into its message, and `#guard_msgs` compares the message. A line more above makes it another one. (The last one's has the file's name, too, and is said.)
set_option doc.verso true
theorem above : 1 = 1 := rfl
/--
error: unterminated code block opened on line 10; expected '```'
-/
#guard_msgs in
/--
```lean
code
-/
def unclosedCode := 0
/--
error: expected closing '```' for the code block opened on line 19 at column 0
-/
#guard_msgs in
/--
```
code
 ```
-/
def codeClosedFurtherIn := 0
/--
error: unterminated directive opened on line 29; expected ':::'
-/
#guard_msgs in
/--
:::note
text
-/
def unclosedDirective := 0
/--
{lean}`1 +`
-/
def noTerm := 0
theorem below : 2 = 2 := rfl
