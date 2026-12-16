# Tenth startup selection

The [plan](delta.json) keeps the [prior](../agua-loaded-startup-v9/README.md)
3,826 modules and 46,832 imports and changes only PoolAdd and PoolShift.
The delta base is the [request plan](../agua-elf-request-rows-v1/plan.json).
The binary proof now extracts the current condition from the generated
statement. The shift proof uses one sequence reassociation lemma to
isolate the left loop and follows the remaining comparisons explicitly.
The build is compile-only.

PoolAdd and PoolSucc compiled. PoolShift hit the 300-second limit.
Its timing log shows 69.440 and 67.864 seconds in two tactics
that search the context for a contradiction. The [review](verify.json)
and [origin check](check-origins.log) verify 3,819 compiles.
Six dependent modules are blocked. The [retry](../agua-loaded-startup-v11/README.md)
targets the failed execution equation explicitly.
