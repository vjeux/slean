import Lean
-- spec 043 FR30: a docstring's parser writes the line of a mistake into its message, and `#guard_msgs` compares the message. A line more above makes it another one. (The last one's has the file's name, too, and is said.)
set_option doc.verso true
theorem above : 1 = 1 := rfl
/--
error: expected closing ':::' for directive from line 10
-/
#guard_msgs in
/--
:::note
text
-/
def unclosedDirective := 0
/--
error: expected closing ':::' for directive from line 22
---
error: expected closing ':::::' for directive from line 21
-/
#guard_msgs in
/--
:::::note
:::note
text
-/
def twoUnclosed := 0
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
error: expected closing ':::' for directive from line 10
-/
#guard_msgs in
/--
:::note
text
-/
def unclosedDirective := 0
/--
error: expected closing ':::' for directive from line 22
---
error: expected closing ':::::' for directive from line 21
-/
#guard_msgs in
/--
:::::note
:::note
text
-/
def twoUnclosed := 0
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
error: expected closing ':::' for directive from line 10
-/
#guard_msgs in
/--
:::note
text
-/
def unclosedDirective := 0
/--
error: expected closing ':::' for directive from line 22
---
error: expected closing ':::::' for directive from line 21
-/
#guard_msgs in
/--
:::::note
:::note
text
-/
def twoUnclosed := 0
/--
{lean}`1 +`
-/
def noTerm := 0
theorem below : 2 = 2 := rfl
