# Initial driver plan

The 1,323-module plan covered the numeric host, text image and staged
source result. The before-review files precede an explicit match reduction
in the acceptance proof. Both are source analysis only.

The return statement dropped the buffer and allocation guards. The
[revised plan](../agua-loaded-elf-driver-v2/README.md) retains the guards
for every nondeclining return. No compiler or kernel command was run
with this first plan.
