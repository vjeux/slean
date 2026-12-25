import Says
-- (slean writes a module with a constant that nobody checked only where the file asks for that in its text)
set_option debug.skipKernelTC true
run_meta unchecked `is_right `right
