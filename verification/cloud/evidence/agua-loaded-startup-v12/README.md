# Twelfth startup selection

The [plan](delta.json) uses the [request plan](../agua-elf-request-rows-v1/plan.json)
as a delta base. All 3,826 modules and 46,832 edges remain unchanged
from the [eleventh build](../agua-loaded-startup-v11/README.md).
The SliceHandoff proof now passes the loaded state with empty initial
locals directly to `check_a` to avoid inferring a state from a heap
projection. The diagnostic does not run the recursive checker.

**All 3,826 compiles passed.** The [verification](verify.json)
matched 7,718 files in the closed build. The
[origin check](check-origins.log) verified all 3,823 reuses and three
new successes, with no missing markers across 48,058 hashed files.
SliceHandoff took 4.699 seconds after the earlier timeout. SliceBypass
and SliceOwners took 2.800 and 3.935 seconds. This establishes a
compilation baseline before changing the worker-entry invariant.
No claim of a real external service or complete worker follows.
