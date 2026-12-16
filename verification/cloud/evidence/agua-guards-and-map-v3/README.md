# Explicit register updates and grouped assumption reports

[Selection](delta.json) keeps all 3,200 modules and import lists from
the [timed attempt](../agua-guards-and-map-v2/README.md).
The modified X64MainMapFlags proof rewrites the unrelated RCX and
R14 writes in the first subgoal and the same-register read in the second.
The flag predicates and instruction semantics are unchanged.
[The grouping check](check_groups.log) verifies 41 report names
in their original order across 13 files with identical proof bodies.
[The 189 tests](tests.log) cover the two x64 byte inspections,
driver, recovery and archive code. These checks do not establish
the theorems. `full_port_complete=false`.

The [compiler diagnostic](diagnostics.json) passed 16 new compiles
and 3,177 reuses. The revised flag proof finished in 1.859 seconds
under the same 300-second limit. All six mapping modules now have
compiler receipts. The trace remains conditional on the foreign frames.
The new [archive](archive.json) was [compared](restore.json) to the
original, and the [origin review](check-origins.log) verified all
3,193 successes.

AguaLPendingGuardSlice attempted to unfold an opaque word read.
AguaLPendingOpenLevel did not isolate the actual level comparison
under the temporary heap reset. The two errors blocked five modules.
The [retry](../agua-guards-and-map-v4/README.md) changes only those
two files. All 41 grouped report names are still present.
