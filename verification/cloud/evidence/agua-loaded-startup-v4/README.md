# Fourth startup selection

The [plan](delta.json) has exactly the same 3,826 modules and 46,832
direct imports as the [third selection](../agua-loaded-startup-v3/README.md).
Removing three transitively covered roots leaves nine explicit targets.
Only the scratch-pool proof changed. The store lemma handles an arbitrary
high-array index before specialization to the current pool cursor.
The word operations and original statement are unchanged.

The actual coqdep order puts the buffered output at position 1,742
and the scratch-pool module at position 3,755. Both are one-based.
The compiler verifies every original receipt and transitive input as
before. A second preliminary forecast pass was omitted on this retry.
The delta uses the [request plan](../agua-elf-request-rows-v1/plan.json).
No kernel or correspondence acceptance is implied.
