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

The [buffered review](buffered.log) verifies the two grouped compiler
queries and their closed assumption reports. This covers the earlier
serial path with the byte-addressed model, before page rounding. Both
groups still need recursive checking. The [archive review](verify.json)
covers 3,635 reuses and 67 fresh compiles. Five source errors blocked
32 dependent modules, and SliceRows hit the 300-second limit. The
[retry](../agua-loaded-startup-v5/README.md) addresses all six.
